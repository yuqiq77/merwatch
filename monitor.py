#!/usr/bin/env python3
"""Mercari (jp.mercari.com) new-listing monitor.

Searches Mercari for the keywords in config.json, remembers which items it has
already seen in state/seen.json, and pushes newly listed items to Telegram
and/or WhatsApp (CallMeBot).

Usage:
  python monitor.py               normal run (search, notify, save state)
  python monitor.py --dry-run     search and print what would be sent; no notify, no save
  python monitor.py --test-notify send a test message to every configured channel
  python monitor.py --chat-id     print Telegram chat ids that have messaged your bot
  python monitor.py --preview     list current results and mark which ones pass the title filter

Environment variables (all optional; set the ones for the channels you use):
  TELEGRAM_BOT_TOKEN, TELEGRAM_CHAT_ID   (chat id may be comma-separated)
  WHATSAPP_PHONE, WHATSAPP_APIKEY        (CallMeBot)
"""
from __future__ import annotations

import argparse
import base64
import html
import json
import os
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from datetime import datetime, timezone

from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.asymmetric.utils import decode_dss_signature

try:
    from zoneinfo import ZoneInfo
except ImportError:  # pragma: no cover
    ZoneInfo = None

ROOT = os.path.dirname(os.path.abspath(__file__))
CONFIG_PATH = os.path.join(ROOT, "config.json")
STATE_PATH = os.path.join(ROOT, "state", "seen.json")

SEARCH_URL = "https://api.mercari.jp/v2/entities:search"
USER_AGENT = (
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)
MAX_SEEN = 5000          # cap on remembered item ids
MAX_NOTIFY_PER_RUN = 10  # anything beyond this is summarised in one message
ERROR_ALERT_EVERY = 6 * 3600


# --------------------------------------------------------------------------- #
# Mercari API (DPoP-signed requests, same as the web client)
# --------------------------------------------------------------------------- #
def _b64u(b: bytes) -> str:
    return base64.urlsafe_b64encode(b).rstrip(b"=").decode()


class Mercari:
    def __init__(self) -> None:
        self._key = ec.generate_private_key(ec.SECP256R1())
        n = self._key.public_key().public_numbers()
        self._jwk = {
            "crv": "P-256",
            "kty": "EC",
            "x": _b64u(n.x.to_bytes(32, "big")),
            "y": _b64u(n.y.to_bytes(32, "big")),
        }

    def _dpop(self, url: str, method: str) -> str:
        header = {"typ": "dpop+jwt", "alg": "ES256", "jwk": self._jwk}
        payload = {
            "iat": int(time.time()),
            "jti": str(uuid.uuid4()),
            "htu": url,
            "htm": method,
            "uuid": str(uuid.uuid4()),
        }
        signing_input = (
            _b64u(json.dumps(header, separators=(",", ":")).encode())
            + "."
            + _b64u(json.dumps(payload, separators=(",", ":")).encode())
        )
        der = self._key.sign(signing_input.encode(), ec.ECDSA(hashes.SHA256()))
        r, s = decode_dss_signature(der)
        return signing_input + "." + _b64u(r.to_bytes(32, "big") + s.to_bytes(32, "big"))

    def search(self, keyword: str, *, exclude: str = "", price_min: int = 0,
               price_max: int = 0, page_size: int = 120) -> list[dict]:
        body = {
            "userId": "",
            "pageSize": page_size,
            "pageToken": "",
            "searchSessionId": uuid.uuid4().hex,
            "indexRouting": "INDEX_ROUTING_UNSPECIFIED",
            "thumbnailTypes": [],
            "searchCondition": {
                "keyword": keyword,
                "excludeKeyword": exclude,
                "sort": "SORT_CREATED_TIME",
                "order": "ORDER_DESC",
                "status": ["STATUS_ON_SALE"],
                "sizeId": [], "categoryId": [], "brandId": [], "sellerId": [],
                "priceMin": price_min, "priceMax": price_max,
                "itemConditionId": [], "shippingPayerId": [], "shippingFromArea": [],
                "shippingMethod": [], "colorId": [], "hasCoupon": False,
                "attributes": [], "itemTypes": [], "skuIds": [],
            },
            "defaultDatasets": ["DATASET_TYPE_MERCARI", "DATASET_TYPE_BEYOND"],
            "serviceFrom": "suruga",
            "withItemBrand": True,
            "withItemSize": False,
            "withItemPromotions": True,
            "withItemSizes": True,
            "withShopname": False,
        }
        last_err: Exception | None = None
        for attempt in range(3):
            req = urllib.request.Request(
                SEARCH_URL,
                data=json.dumps(body).encode(),
                method="POST",
                headers={
                    "DPoP": self._dpop(SEARCH_URL, "POST"),
                    "X-Platform": "web",
                    "Accept": "application/json",
                    "Content-Type": "application/json",
                    "User-Agent": USER_AGENT,
                },
            )
            try:
                with urllib.request.urlopen(req, timeout=20) as resp:
                    return json.load(resp).get("items", [])
            except urllib.error.HTTPError as e:
                detail = e.read()[:300].decode(errors="replace")
                last_err = RuntimeError(f"HTTP {e.code} from Mercari: {detail}")
                if e.code < 500 and e.code != 429:
                    break
            except (urllib.error.URLError, TimeoutError) as e:
                last_err = e
            time.sleep(2 * (attempt + 1))
        raise RuntimeError(f"search {keyword!r} failed: {last_err}")


def item_url(item: dict) -> str:
    if item.get("itemType") == "ITEM_TYPE_BEYOND":
        return f"https://jp.mercari.com/shops/product/{item['id']}"
    return f"https://jp.mercari.com/item/{item['id']}"


def item_photo(item: dict) -> str | None:
    # Regular listings: full-size JPEG (search thumbnails are webp, which
    # Telegram's sendPhoto does not reliably accept).
    if item.get("itemType") != "ITEM_TYPE_BEYOND" and str(item.get("id", "")).startswith("m"):
        return f"https://static.mercdn.net/item/detail/orig/photos/{item['id']}_1.jpg"
    thumbs = item.get("thumbnails") or []
    if thumbs:
        return thumbs[0]
    photos = item.get("photos") or []
    if photos and isinstance(photos[0], dict):
        return photos[0].get("uri")
    return None


# --------------------------------------------------------------------------- #
# Filtering
# --------------------------------------------------------------------------- #
def passes_filter(title: str, cfg: dict) -> bool:
    t = title.lower()
    flt = cfg.get("title_filter") or {}
    for group in flt.get("all_of", []):
        if not any(w.lower() in t for w in group):
            return False
    if any(w.lower() in t for w in flt.get("none_of", [])):
        return False
    return True


# --------------------------------------------------------------------------- #
# Notifiers
# --------------------------------------------------------------------------- #
def _http_json(url: str, payload: dict, timeout: int = 20) -> dict:
    req = urllib.request.Request(
        url,
        data=json.dumps(payload).encode(),
        method="POST",
        headers={"Content-Type": "application/json"},
    )
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return json.load(resp)
    except urllib.error.HTTPError as e:
        return {"ok": False, "description": f"HTTP {e.code}: {e.read()[:300].decode(errors='replace')}"}
    except Exception as e:  # noqa: BLE001  network down / timeout / bad JSON: never crash the run
        return {"ok": False, "description": f"{type(e).__name__}: {e}"}


class Telegram:
    def __init__(self, token: str, chat_ids: list[str]) -> None:
        self.base = f"https://api.telegram.org/bot{token}"
        self.chat_ids = chat_ids

    def send(self, text_html: str, photo: str | None = None,
             button: tuple[str, str] | None = None) -> bool:
        ok_all = True
        markup = {"inline_keyboard": [[{"text": button[0], "url": button[1]}]]} if button else None
        for chat_id in self.chat_ids:
            res = {"ok": False}
            if photo:
                payload = {"chat_id": chat_id, "photo": photo, "caption": text_html[:1024],
                           "parse_mode": "HTML"}
                if markup:
                    payload["reply_markup"] = markup
                res = _http_json(f"{self.base}/sendPhoto", payload)
                if not res.get("ok"):
                    print(f"[telegram] sendPhoto failed ({res.get('description')}), sending text instead",
                          file=sys.stderr)
            if not res.get("ok"):
                # no photo, or Telegram could not fetch it -> plain text
                payload = {"chat_id": chat_id, "text": text_html[:4096], "parse_mode": "HTML",
                           "disable_web_page_preview": False}
                if markup:
                    payload["reply_markup"] = markup
                res = _http_json(f"{self.base}/sendMessage", payload)
            if not res.get("ok"):
                print(f"[telegram] send to {chat_id} failed: {res.get('description')}", file=sys.stderr)
                ok_all = False
        return ok_all


class WhatsAppCallMeBot:
    def __init__(self, phone: str, apikey: str) -> None:
        self.phone = phone
        self.apikey = apikey

    def send(self, text: str) -> bool:
        qs = urllib.parse.urlencode({"phone": self.phone, "text": text, "apikey": self.apikey})
        try:
            with urllib.request.urlopen(f"https://api.callmebot.com/whatsapp.php?{qs}", timeout=30) as r:
                body = r.read().decode(errors="replace")
        except Exception as e:  # noqa: BLE001
            print(f"[whatsapp] send failed: {e}", file=sys.stderr)
            return False
        if "error" in body.lower() and "queued" not in body.lower():
            print(f"[whatsapp] send failed: {body[:200]}", file=sys.stderr)
            return False
        return True


class Notifier:
    def __init__(self) -> None:
        self.telegram = None
        self.whatsapp = None
        tok = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
        chats = [c.strip() for c in os.environ.get("TELEGRAM_CHAT_ID", "").split(",") if c.strip()]
        if tok and chats:
            self.telegram = Telegram(tok, chats)
        phone = os.environ.get("WHATSAPP_PHONE", "").strip()
        key = os.environ.get("WHATSAPP_APIKEY", "").strip()
        if phone and key:
            self.whatsapp = WhatsAppCallMeBot(phone, key)

    @property
    def configured(self) -> bool:
        return bool(self.telegram or self.whatsapp)

    def text(self, title: str, lines: list[str], link: str | None = None) -> bool:
        ok = True
        if self.telegram:
            body = f"<b>{html.escape(title)}</b>\n" + "\n".join(html.escape(l) for l in lines)
            if link:
                body += f"\n{html.escape(link)}"
            ok &= self.telegram.send(body)
        if self.whatsapp:
            body = f"*{title}*\n" + "\n".join(lines) + (f"\n{link}" if link else "")
            ok &= self.whatsapp.send(body)
        if not self.configured:
            print(f"[no notifier] {title} | {' | '.join(lines)} {link or ''}")
        return ok

    def item(self, item: dict, keyword: str, tz) -> bool:
        name = item.get("name", "")
        price = int(item.get("price") or 0)
        created = int(item.get("created") or 0)
        url = item_url(item)
        listed = datetime.fromtimestamp(created, tz).strftime("%m-%d %H:%M") if created else "?"
        ago = max(0, int((time.time() - created) // 60)) if created else None
        ago_s = f"（{ago} 分钟前）" if ago is not None else ""
        shop = " · Shops" if item.get("itemType") == "ITEM_TYPE_BEYOND" else ""

        results = []
        if self.telegram:
            cap = (
                f"🆕 <b>煤炉上新{shop}</b>\n"
                f"<b>{html.escape(name)}</b>\n"
                f"💴 ¥{price:,}\n"
                f"🕒 {listed}{ago_s}\n"
                f"🔎 {html.escape(keyword)}\n"
                f"{html.escape(url)}"
            )
            results.append(self.telegram.send(cap, photo=item_photo(item), button=("在煤炉打开", url)))
        if self.whatsapp:
            msg = f"🆕 *煤炉上新{shop}*\n{name}\n💴 ¥{price:,}\n🕒 {listed}{ago_s}\n{url}"
            results.append(self.whatsapp.send(msg))
        if not self.configured:
            print(f"[no notifier] NEW ¥{price:,} {listed}{ago_s} {name} {url}")
            return True
        # True if at least one channel delivered; caller retries next run otherwise
        return any(results)


# --------------------------------------------------------------------------- #
# State
# --------------------------------------------------------------------------- #
def load_json(path: str, default):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except FileNotFoundError:
        return default


def save_state(state: dict) -> None:
    seen = state["seen"]
    if len(seen) > MAX_SEEN:
        keep = sorted(seen.items(), key=lambda kv: kv[1], reverse=True)[:MAX_SEEN]
        state["seen"] = dict(keep)
    os.makedirs(os.path.dirname(STATE_PATH), exist_ok=True)
    tmp = STATE_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(state, f, ensure_ascii=False, indent=1, sort_keys=True)
        f.write("\n")
    os.replace(tmp, STATE_PATH)


# --------------------------------------------------------------------------- #
# Main
# --------------------------------------------------------------------------- #
def get_tz(name: str):
    if ZoneInfo:
        try:
            return ZoneInfo(name)
        except Exception:  # noqa: BLE001
            pass
    return timezone.utc


def run(dry_run: bool) -> int:
    cfg = load_json(CONFIG_PATH, None)
    if not cfg or not cfg.get("keywords"):
        print("config.json missing or has no keywords", file=sys.stderr)
        return 2
    tz = get_tz(cfg.get("timezone", "Asia/Tokyo"))
    state = load_json(STATE_PATH, {})
    state.setdefault("seen", {})
    state.setdefault("initialized_keywords", [])
    state.setdefault("last_error_alert", 0)
    seen: dict = state["seen"]

    notifier = Notifier()
    if not notifier.configured and not dry_run:
        print("warning: no TELEGRAM_* or WHATSAPP_* env set; results only go to the log", file=sys.stderr)

    api = Mercari()
    now = time.time()
    max_age = float(cfg.get("max_age_hours") or 0) * 3600
    new_items: dict[str, tuple[dict, str]] = {}
    errors: list[str] = []
    seeded: list[tuple[str, int]] = []
    ok_keywords = 0

    for kw in cfg["keywords"]:
        try:
            items = api.search(
                kw,
                exclude=cfg.get("exclude_keyword", ""),
                price_min=int(cfg.get("price_min") or 0),
                price_max=int(cfg.get("price_max") or 0),
            )
        except Exception as e:  # noqa: BLE001
            errors.append(str(e))
            print(f"[error] {e}", file=sys.stderr)
            continue
        ok_keywords += 1
        first_time = kw not in state["initialized_keywords"]
        matched = 0
        for it in items:
            iid = it.get("id")
            if not iid:
                continue
            created = int(it.get("created") or 0)
            if iid in seen:
                continue
            seen[iid] = created
            if first_time:
                continue  # first run for this keyword: remember silently
            if max_age and created and now - created > max_age:
                continue
            if not passes_filter(it.get("name", ""), cfg):
                print(f"  skip (filter) {iid} {it.get('name', '')[:50]}")
                continue
            matched += 1
            new_items.setdefault(iid, (it, kw))
        if first_time:
            state["initialized_keywords"].append(kw)
            n_match = sum(1 for it in items if passes_filter(it.get("name", ""), cfg))
            seeded.append((kw, n_match))
        print(f"[{kw}] {len(items)} results, {matched} new{' (seeded)' if first_time else ''}")

    # ---- notify ----
    ordered = sorted(new_items.values(), key=lambda p: int(p[0].get("created") or 0))
    if dry_run:
        for it, kw in ordered:
            print(f"WOULD NOTIFY ¥{it.get('price')} {it.get('name')} {item_url(it)} [{kw}]")
        print(f"dry run: {len(ordered)} new, {len(seeded)} keyword(s) would be seeded; state not saved")
        return 0

    if seeded:
        lines = [f"· {kw}：当前在售且符合过滤 {n} 件" for kw, n in seeded]
        lines.append("之后出现的新上架会推送给你。")
        notifier.text("✅ 煤炉监控已启动", lines)

    for it, kw in ordered[:MAX_NOTIFY_PER_RUN]:
        if not notifier.item(it, kw, tz):
            seen.pop(it["id"], None)  # every channel failed -> try again next run
            errors.append(f"notify failed for {it['id']}")
        time.sleep(0.6)
    if len(ordered) > MAX_NOTIFY_PER_RUN:
        rest = ordered[MAX_NOTIFY_PER_RUN:]
        notifier.text(
            f"…另外还有 {len(rest)} 件新上架",
            [f"¥{int(it.get('price') or 0):,} {it.get('name', '')[:40]}" for it, _ in rest[:20]],
        )

    # ---- errors ----
    if ok_keywords == 0 and errors:
        if now - float(state["last_error_alert"]) > ERROR_ALERT_EVERY:
            notifier.text("⚠️ 煤炉监控出错", [errors[0][:300], "（6 小时内不再重复提醒）"])
            state["last_error_alert"] = now
        save_state(state)
        return 1

    save_state(state)
    print(f"done: {len(ordered)} notified, {len(seen)} ids remembered")
    return 0


def preview() -> int:
    """Show every current search result and whether the title filter keeps it."""
    cfg = load_json(CONFIG_PATH, None)
    tz = get_tz(cfg.get("timezone", "Asia/Tokyo"))
    api = Mercari()
    shown = set()
    for kw in cfg["keywords"]:
        items = api.search(kw, exclude=cfg.get("exclude_keyword", ""),
                           price_min=int(cfg.get("price_min") or 0),
                           price_max=int(cfg.get("price_max") or 0))
        print(f"\n=== {kw} ({len(items)} on sale)")
        for it in items:
            if it["id"] in shown:
                continue
            shown.add(it["id"])
            mark = "✅" if passes_filter(it.get("name", ""), cfg) else "  "
            ts = datetime.fromtimestamp(int(it.get("created") or 0), tz).strftime("%m-%d %H:%M")
            print(f"{mark} {ts} ¥{int(it.get('price') or 0):>6,}  {it.get('name', '')[:60]}")
    print("\n✅ = would be pushed if it were newly listed")
    return 0


def print_chat_ids() -> int:
    tok = os.environ.get("TELEGRAM_BOT_TOKEN", "").strip()
    if not tok:
        print("set TELEGRAM_BOT_TOKEN first", file=sys.stderr)
        return 2
    with urllib.request.urlopen(f"https://api.telegram.org/bot{tok}/getUpdates", timeout=20) as r:
        data = json.load(r)
    chats = {}
    for upd in data.get("result", []):
        msg = upd.get("message") or upd.get("channel_post") or {}
        chat = msg.get("chat") or {}
        if chat.get("id"):
            chats[chat["id"]] = chat.get("title") or chat.get("username") or chat.get("first_name")
    if not chats:
        print("no messages yet: open your bot in Telegram, press Start / send any message, then rerun")
        return 1
    for cid, name in chats.items():
        print(f"{cid}\t{name}")
    return 0


def main() -> int:
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--test-notify", action="store_true")
    ap.add_argument("--chat-id", action="store_true")
    ap.add_argument("--preview", action="store_true")
    ap.add_argument("--state", help="state file path (default: state/seen.json)")
    args = ap.parse_args()
    load_dotenv(os.path.join(ROOT, ".env"))
    if args.state:
        global STATE_PATH
        STATE_PATH = os.path.abspath(args.state)
    if args.preview:
        return preview()
    if args.chat_id:
        return print_chat_ids()
    if args.test_notify:
        n = Notifier()
        if not n.configured:
            print("no notifier configured (set TELEGRAM_* / WHATSAPP_* in .env or env vars)", file=sys.stderr)
            return 2
        ok = n.text("🔔 测试消息", ["煤炉监控的推送通道工作正常，下一条是商品卡片示例。"])
        # a real (already sold) listing, so the card shows a real photo and link
        sample = {
            "id": "m76418342365",
            "name": "【示例·已售出】Claude Code ぬいぐるみ ステッカーセット",
            "price": "4000",
            "created": str(int(time.time()) - 180),
            "itemType": "ITEM_TYPE_MERCARI",
        }
        cfg = load_json(CONFIG_PATH, {}) or {}
        ok = n.item(sample, "Claude ぬいぐるみ", get_tz(cfg.get("timezone", "Asia/Tokyo"))) and ok
        print("sent" if ok else "FAILED (see errors above)")
        return 0 if ok else 1
    return run(args.dry_run)


def load_dotenv(path: str) -> None:
    """Local convenience: read KEY=VALUE lines from .env (never committed).
    Real environment variables (e.g. GitHub secrets) take precedence."""
    try:
        with open(path, encoding="utf-8") as f:
            lines = f.read().splitlines()
    except FileNotFoundError:
        return
    for line in lines:
        line = line.strip()
        if not line or line.startswith("#") or "=" not in line:
            continue
        k, v = line.split("=", 1)
        v = v.strip().strip('"').strip("'")
        if v and not os.environ.get(k.strip()):
            os.environ[k.strip()] = v


if __name__ == "__main__":
    sys.exit(main())
