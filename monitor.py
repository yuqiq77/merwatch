#!/usr/bin/env python3
"""New-listing monitor for Japanese second-hand marketplaces.

Searches 煤炉 (Mercari), ラクマ, Yahoo!フリマ and Yahoo!オークション for the keywords
in config.json, keeps the items whose title passes the filter, remembers them in
state/seen.json, and pushes new ones to Telegram and/or WhatsApp (CallMeBot).
Also watches a few official pages for free sticker/swag giveaways (giveaways.py).

Usage:
  python monitor.py               normal run (search, notify, save state)
  python monitor.py --dry-run     search and print what would be sent; no notify, no save
  python monitor.py --preview     list current matches (and near misses) per platform
  python monitor.py --test-notify send a test message to every configured channel
  python monitor.py --chat-id     print Telegram chat ids that have messaged your bot

Environment variables (or a local .env file):
  TELEGRAM_BOT_TOKEN, TELEGRAM_CHAT_ID   (chat id may be comma-separated)
  WHATSAPP_PHONE, WHATSAPP_APIKEY        (CallMeBot)
"""
from __future__ import annotations

import argparse
import hashlib
import html
import json
import re
import os
import sys
import time
import unicodedata
import urllib.error
import urllib.parse
import urllib.request
import uuid
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime, timezone

import giveaways
import sources

try:
    from zoneinfo import ZoneInfo
except ImportError:  # pragma: no cover
    ZoneInfo = None

ROOT = os.path.dirname(os.path.abspath(__file__))
CONFIG_PATH = os.path.join(ROOT, "config.json")
STATE_PATH = os.path.join(ROOT, "state", "seen.json")

MAX_SEEN = 5000            # cap on remembered item keys
MAX_NOTIFY_PER_RUN = 10    # anything beyond this is summarised in one message
STARTUP_LIST_PER_SOURCE = 8
ALERT_EVERY = 6 * 3600     # min seconds between "source is failing" alerts
ALERT_AFTER = 30 * 60      # a source must fail this long in a row before we alert (ignore blips)


# --------------------------------------------------------------------------- #
# Config / filtering
# --------------------------------------------------------------------------- #
_ASCII_TERM = re.compile(r"^[\x20-\x7e]+$")
_term_cache: dict[str, re.Pattern] = {}


def term_in(word: str, title_lower: str) -> bool:
    """Does a filter word occur in a (lower-cased) title?

    - Pure-ASCII words match as whole words, with an optional plural s/es, so
      "pin" does not fire on "pink"/"shipping" and "anthropic" not on
      "misanthropic". Only ASCII letters/digits count as word characters, so
      "clawdポーチ" and "Claude Codeで…" still match.
    - A trailing "*" makes an ASCII word a prefix ("misanthrop*").
    - Words with any non-ASCII character (Japanese) match as plain substrings.
    """
    w = word.lower()
    if not _ASCII_TERM.match(w):
        return w in title_lower
    pat = _term_cache.get(w)
    if pat is None:
        if w.endswith("*"):
            body, tail = re.escape(w[:-1]), ""
        else:
            body, tail = re.escape(w), r"(?:s|es)?(?![a-z0-9])"
        pat = _term_cache[w] = re.compile(r"(?<![a-z0-9])" + body + tail)
    return pat.search(title_lower) is not None


def classify(title: str, cfg: dict) -> str | None:
    """Return the matching kind label for a title, or None if it is filtered out.

    title_filter (current format):
      brand    title must contain one of these, or satisfy brand_weak
      brand_weak  {"words": [...], "needs_any": [...]}: a weak brand word (bare
               "claude", also a common name) counts only next to a context word
      kinds    {label: {"enabled": bool, "words": [...]}}; an enabled kind's word → match
      generic  words like 公式/ノベルティ that count only if no *disabled* kind's word
               is present (so 「公式ステッカー」 stays out while stickers are off)
      brand_direct  brand words distinctive enough to need no kind word at all
               (e.g. anthropic, clawd); same disabled-kind rule as generic
      none_of  any of these → never match
    The older {"all_of": [[...], ...], "none_of": [...]} format still works.
    Word matching rules: see term_in().
    """
    t = title.lower()
    flt = cfg.get("title_filter") or {}

    def hit(words):
        return any(term_in(w, t) for w in words)

    if hit(flt.get("none_of", [])):
        return None
    if "brand" in flt:
        weak = flt.get("brand_weak") or {}
        if not (hit(flt["brand"]) or (hit(weak.get("words", [])) and hit(weak.get("needs_any", [])))):
            return None
        kinds = flt.get("kinds", {})
        for label, k in kinds.items():
            if k.get("enabled", True) and hit(k.get("words", [])):
                return label
        if any(not k.get("enabled", True) and hit(k.get("words", [])) for k in kinds.values()):
            return None  # e.g. a sticker listing while stickers are switched off
        if hit(flt.get("generic", [])) or hit(flt.get("brand_direct", [])):
            return flt.get("generic_label", "周边")
        return None
    for group in flt.get("all_of", []):
        if not hit(group):
            return None
    return ""


def passes_filter(title: str, cfg: dict) -> bool:
    return classify(title, cfg) is not None


def near_miss(title: str, cfg: dict) -> bool:
    """Title has a brand word but was filtered out."""
    flt = cfg.get("title_filter") or {}
    words = (flt.get("brand") or ((flt.get("all_of") or [[]])[0])) + (flt.get("brand_weak") or {}).get("words", [])
    t = title.lower()
    return any(term_in(w, t) for w in words)


def in_price_range(item: dict, cfg: dict) -> bool:
    """price_min/price_max are in JPY, so they only apply to JPY-priced items."""
    if item.get("currency", "JPY") != "JPY":
        return True
    lo, hi = int(cfg.get("price_min") or 0), int(cfg.get("price_max") or 0)
    p = item.get("price") or 0
    return not ((lo and p < lo) or (hi and p > hi))


_CURRENCY_SIGNS = {"JPY": "¥", "USD": "US$", "EUR": "€", "GBP": "£", "AUD": "A$", "CAD": "C$", "HKD": "HK$"}


def fmt_price(amount, currency: str | None = None) -> str:
    cur = currency or "JPY"
    if cur == "JPY":
        return f"¥{int(amount):,}"
    sign = _CURRENCY_SIGNS.get(cur)
    return f"{sign}{amount:,.2f}" if sign else f"{cur} {amount:,.2f}"


# sales talk that sellers add or drop between relistings of the same thing
_FILLER = re.compile(r"期間限定|数量限定|新品|未使用|未開封|正規品|最新|即購入ok|即購入可|即購入歓迎|送料無料|匿名配送|値下げ|お値下げ")


def repeat_key(item: dict, cfg: dict) -> str | None:
    """Same key = same product relisted, by any seller on any platform. None for kinds
    without a repeat limit (config: repeat_limit = {"days": 14, "kinds": [...]})."""
    lim = cfg.get("repeat_limit") or {}
    if not lim.get("days") or item.get("kind") not in lim.get("kinds", []):
        return None
    t = re.sub(r"[\W_]+", "", _FILLER.sub("", unicodedata.normalize("NFKC", item["name"]).lower()))
    return f"{t}|{item.get('currency') or 'JPY'}" if t else None


def drop_repeats(new: list[tuple[dict, str]], recent: dict, cfg: dict, now: float) -> tuple[list, list]:
    """Split new listings into (to announce, repeats). A repeat was announced within the
    window at the same price or less; cheaper ones go through, noting the earlier price.
    When one run finds several of the same product, the cheapest is kept."""
    window = (cfg.get("repeat_limit") or {}).get("days", 0) * 86400
    out, dropped, taken = [], [], set()
    for it, kw in sorted(new, key=lambda p: p[0].get("price") or 0):
        k = repeat_key(it, cfg)
        last = recent.get(k) if k else None
        if last and now - last[0] >= window:
            last = None
        if k and (k in taken or (last and it["price"] >= last[1])):
            dropped.append(it)
            continue
        if k:
            taken.add(k)
        out.append((dict(it, was=last[1]) if last else it, kw))
    return out, dropped


def source_cfg(cfg: dict, sid: str) -> dict:
    """Config as seen by one source: sources.<sid>.kinds = {label: bool} overrides which
    kinds are on for that platform only (e.g. stickers on Mercari but nowhere else)."""
    v = (cfg.get("sources") or {}).get(sid)
    switches = v.get("kinds") if isinstance(v, dict) else None
    if not switches:
        return cfg
    flt = cfg.get("title_filter") or {}
    unknown = set(switches) - set(flt.get("kinds", {}))
    if unknown:  # a typo here would otherwise silently do nothing
        print(f"warning: sources.{sid}.kinds has unknown kind(s): {', '.join(sorted(unknown))}", file=sys.stderr)
    kinds = {label: dict(k, enabled=switches.get(label, k.get("enabled", True)))
             for label, k in flt.get("kinds", {}).items()}
    return dict(cfg, title_filter=dict(flt, kinds=kinds))


def rules_id(scfg: dict) -> str:
    """Fingerprint of the rules deciding what matches, to notice when they change."""
    rules = [scfg.get("title_filter"), scfg.get("price_min"), scfg.get("price_max")]
    return hashlib.sha1(json.dumps(rules, sort_keys=True, ensure_ascii=False).encode()).hexdigest()[:12]


def enabled_sources(cfg: dict):
    """Yield (source_id, label, search_fn, keywords) for each enabled source."""
    src_cfg = cfg.get("sources") or {"mercari": True}
    for sid, (label, fn) in sources.SOURCES.items():
        v = src_cfg.get(sid, False)
        if isinstance(v, dict):
            if not v.get("enabled", True):
                continue
            kws = v.get("keywords") or cfg["keywords"]
        elif v:
            kws = cfg["keywords"]
        else:
            continue
        yield sid, label, fn, kws


def fetch_all(cfg: dict) -> list[tuple[str, str, list[tuple[str, list | Exception]]]]:
    """Query all enabled sources in parallel (keywords stay sequential per site).

    Returns [(source_id, label, [(keyword, items or the exception), ...]), ...]
    in the configured source order. A source stops at its first error.
    """
    def one(sid, fn, kws):
        res = []
        for i, kw in enumerate(kws):
            if i and sid != "mercari":
                time.sleep(0.5)  # be gentle with HTML pages
            try:
                res.append((kw, fn(kw, cfg)))
            except Exception as e:  # noqa: BLE001  one broken site must not stop the others
                res.append((kw, e))
                break
        return res

    srcs = list(enabled_sources(cfg))
    with ThreadPoolExecutor(max_workers=max(1, len(srcs))) as pool:
        futs = [pool.submit(one, sid, fn, kws) for sid, _, fn, kws in srcs]
        return [(sid, label, f.result()) for (sid, label, _, _), f in zip(srcs, futs)]


def get_tz(name: str):
    if ZoneInfo:
        try:
            return ZoneInfo(name)
        except Exception:  # noqa: BLE001
            pass
    return timezone.utc


def fmt_time(ts: int, tz) -> str:
    return datetime.fromtimestamp(ts, tz).strftime("%m-%d %H:%M")


def fmt_ago(ts: int) -> str:
    mins = max(0, int((time.time() - ts) // 60))
    if mins < 120:
        return f"{mins} 分钟前"
    if mins < 48 * 60:
        return f"{mins // 60} 小时前"
    return f"{mins // 1440} 天前"


# --------------------------------------------------------------------------- #
# Notifiers
# --------------------------------------------------------------------------- #
def _http_json(url: str, payload: dict, timeout: int = 20) -> dict:
    req = urllib.request.Request(url, data=json.dumps(payload).encode(), method="POST",
                                 headers={"Content-Type": "application/json"})
    try:
        with urllib.request.urlopen(req, timeout=timeout) as resp:
            return json.load(resp)
    except urllib.error.HTTPError as e:
        return {"ok": False, "description": f"HTTP {e.code}: {e.read()[:300].decode(errors='replace')}"}
    except Exception as e:  # noqa: BLE001  network down / timeout / bad JSON: never crash the run
        return {"ok": False, "description": f"{type(e).__name__}: {e}"}


def _download(url: str, limit: int = 9 * 1024 * 1024) -> bytes | None:
    try:
        req = urllib.request.Request(url, headers={"User-Agent": sources.UA})
        with urllib.request.urlopen(req, timeout=15) as r:
            data = r.read(limit + 1)
        return data if 0 < len(data) <= limit else None
    except Exception:  # noqa: BLE001
        return None


def _http_multipart(url: str, fields: dict, file_field: str, filename: str, data: bytes) -> dict:
    boundary = uuid.uuid4().hex
    parts = []
    for k, v in fields.items():
        parts.append(f'--{boundary}\r\nContent-Disposition: form-data; name="{k}"\r\n\r\n{v}\r\n'.encode())
    parts.append(f'--{boundary}\r\nContent-Disposition: form-data; name="{file_field}"; '
                 f'filename="{filename}"\r\nContent-Type: image/jpeg\r\n\r\n'.encode() + data + b"\r\n")
    parts.append(f"--{boundary}--\r\n".encode())
    req = urllib.request.Request(url, data=b"".join(parts), method="POST",
                                 headers={"Content-Type": f"multipart/form-data; boundary={boundary}"})
    try:
        with urllib.request.urlopen(req, timeout=40) as resp:
            return json.load(resp)
    except urllib.error.HTTPError as e:
        return {"ok": False, "description": f"HTTP {e.code}: {e.read()[:300].decode(errors='replace')}"}
    except Exception as e:  # noqa: BLE001
        return {"ok": False, "description": f"{type(e).__name__}: {e}"}


class Telegram:
    def __init__(self, token: str, chat_ids: list[str]) -> None:
        self.base = f"https://api.telegram.org/bot{token}"
        self.chat_ids = chat_ids
        self._img_cache: dict[str, bytes | None] = {}

    def _upload_photo(self, chat_id: str, photo: str, caption: str, markup: dict | None) -> dict:
        """Some image hosts refuse Telegram's fetcher; download it ourselves and upload the bytes."""
        if photo not in self._img_cache:
            self._img_cache[photo] = _download(photo)
        data = self._img_cache[photo]
        if not data:
            return {"ok": False, "description": "could not download image"}
        fields = {"chat_id": chat_id, "caption": caption, "parse_mode": "HTML"}
        if markup:
            fields["reply_markup"] = json.dumps(markup)
        return _http_multipart(f"{self.base}/sendPhoto", fields, "photo", "photo.jpg", data)

    def send(self, text_html: str, photo: str | None = None,
             button: tuple[str, str] | None = None, preview: bool = True) -> bool:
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
                    first_err = res.get("description")
                    res = self._upload_photo(chat_id, photo, text_html[:1024], markup)
                    if res.get("ok"):
                        print(f"[telegram] photo URL refused ({first_err}); uploaded the image instead")
                    else:
                        print(f"[telegram] photo failed ({first_err} / upload: {res.get('description')}), "
                              "sending text instead", file=sys.stderr)
            if not res.get("ok"):
                payload = {"chat_id": chat_id, "text": text_html[:4096], "parse_mode": "HTML",
                           "disable_web_page_preview": not preview}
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
            print(f"[whatsapp] send failed: {type(e).__name__}", file=sys.stderr)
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
            ok &= self.whatsapp.send(f"*{title}*\n" + "\n".join(lines) + (f"\n{link}" if link else ""))
        if not self.configured:
            print(f"[no notifier] {title} | {' | '.join(lines)} {link or ''}")
        return ok

    def listing(self, title: str, sections: list[tuple[str, list[dict]]]) -> bool:
        """A compact message: per section a header line plus linked items."""
        tg = [f"<b>{html.escape(title)}</b>"]
        wa = [f"*{title}*"]
        for header, items in sections:
            tg.append("")
            tg.append(html.escape(header))
            wa.append("")
            wa.append(header)
            for it in items:
                label = f"{fmt_price(it['price'], it.get('currency'))} {it['name'][:40]}"
                if it.get("kind"):
                    label = f"{it['kind'].split(' ')[0]} {label}"
                tg.append(f'• <a href="{html.escape(it["url"])}">{html.escape(label)}</a>')
                wa.append(f"• {label}\n  {it['url']}")
        ok = True
        if self.telegram:
            ok &= self.telegram.send("\n".join(tg), preview=False)
        if self.whatsapp:
            ok &= self.whatsapp.send("\n".join(wa))
        if not self.configured:
            print("[no notifier]\n" + "\n".join(wa))
        return ok

    def item(self, it: dict, keyword: str, tz) -> bool:
        a = it.get("auction")
        head = f"🔨 {it['source']} 新拍卖" if a else f"🆕 {it['source']} 上新"
        if it.get("kind"):
            head += f" · {it['kind']}"
        cur = it.get("currency")
        lines = []
        if a:
            lines.append(f"💴 当前 {fmt_price(it['price'], cur)} · {a['bids']} 次出价")
            if a.get("buy_now"):
                lines.append(f"🏷 一口价 {fmt_price(a['buy_now'], cur)}")
            if a.get("end"):
                lines.append(f"⏳ 截止 {fmt_time(a['end'], tz)}")
        else:
            lines.append(f"💴 {fmt_price(it['price'], cur)}")
        if it.get("was"):
            lines.append(f"📉 比上次推的便宜（上次 {fmt_price(it['was'], cur)}）")
        if it.get("ship_from"):
            lines.append(f"📍 发货地 {it['ship_from']}")
        if it.get("created"):
            lines.append(f"🕒 {fmt_time(it['created'], tz)}（{fmt_ago(it['created'])}）")
        else:
            lines.append("🕒 刚刚发现")
        lines.append(f"🔎 {keyword}")

        results = []
        if self.telegram:
            cap = (f"<b>{html.escape(head)}</b>\n<b>{html.escape(it['name'])}</b>\n"
                   + "\n".join(html.escape(l) for l in lines) + f"\n{html.escape(it['url'])}")
            results.append(self.telegram.send(cap, photo=it.get("photo"),
                                              button=(f"在 {it['source']} 打开", it["url"])))
        if self.whatsapp:
            results.append(self.whatsapp.send(f"*{head}*\n{it['name']}\n" + "\n".join(lines) + f"\n{it['url']}"))
        if not self.configured:
            print(f"[no notifier] {head} | {it['name']} | {' | '.join(lines)} | {it['url']}")
            return True
        return any(results)  # retried next run only if every channel failed


# --------------------------------------------------------------------------- #
# State
# --------------------------------------------------------------------------- #
def load_json(path: str, default):
    try:
        with open(path, encoding="utf-8") as f:
            return json.load(f)
    except FileNotFoundError:
        return default


def load_state() -> dict:
    st = load_json(STATE_PATH, {}) or {}
    st.setdefault("seen", {})
    init = set(st.get("initialized", []))
    # v1 state only tracked Mercari keywords
    for kw in st.pop("initialized_keywords", []) or []:
        init.add(f"mercari|{kw}")
    st["initialized"] = init
    st.pop("last_error_alert", None)
    st.setdefault("source_health", {})
    st.setdefault("giveaways", {})  # see giveaways.check()
    st.setdefault("rules", {})  # source id -> rules_id() of its last successful run
    return st


def save_state(st: dict) -> None:
    seen = st["seen"]
    if len(seen) > MAX_SEEN:
        st["seen"] = dict(sorted(seen.items(), key=lambda kv: kv[1], reverse=True)[:MAX_SEEN])
    out = dict(st, initialized=sorted(st["initialized"]))
    os.makedirs(os.path.dirname(STATE_PATH), exist_ok=True)
    tmp = STATE_PATH + ".tmp"
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(out, f, ensure_ascii=False, indent=1, sort_keys=True)
        f.write("\n")
    os.replace(tmp, STATE_PATH)


# --------------------------------------------------------------------------- #
# Main run
# --------------------------------------------------------------------------- #
def run(dry_run: bool) -> int:
    cfg = load_json(CONFIG_PATH, None)
    if not cfg or not cfg.get("keywords"):
        print("config.json missing or has no keywords", file=sys.stderr)
        return 2
    tz = get_tz(cfg.get("timezone", "Asia/Tokyo"))
    st = load_state()
    seen: dict = st["seen"]
    notifier = Notifier()
    if not notifier.configured and not dry_run:
        print("warning: no TELEGRAM_* / WHATSAPP_* configured; results only go to the log", file=sys.stderr)

    now = time.time()
    max_age = float(cfg.get("max_age_hours") or 0) * 3600
    new_items: dict[str, tuple[dict, str]] = {}
    startup: dict[str, dict[str, dict]] = {}   # label -> key -> item, for first-run summary
    health_msgs: list[tuple[str, list[str]]] = []

    def track_health(sid: str, label: str, failure: str | None) -> None:
        health = st["source_health"]
        if failure:
            h = health.setdefault(sid, {"since": int(now)})
            h["last_error"] = failure[:200]  # readable in the public state file for debugging
            h["fails"] = h.get("fails", 0) + 1
            if now - h["since"] >= ALERT_AFTER and now - h.get("alerted", 0) > ALERT_EVERY:
                health_msgs.append((f"⚠️ {label} 抓取失败", [
                    failure[:300],
                    f"从 {fmt_time(h['since'], tz)} 起持续失败（连续 {h['fails']} 次）；"
                    "其他平台照常监控，6 小时内不再重复提醒。"]))
                h["alerted"] = int(now)
        elif sid in health:
            h = health.pop(sid)
            if h.get("alerted"):
                health_msgs.append((f"✅ {label} 已恢复", ["抓取恢复正常。"]))
            else:
                print(f"[{label}] recovered after a short blip ({h.get('fails', 1)} failed run(s)): {h.get('last_error')}")

    # official giveaway pages are checked alongside the marketplaces
    with ThreadPoolExecutor(max_workers=1) as pool:
        watch = pool.submit(giveaways.check, st["giveaways"]) if cfg.get("giveaways", True) else None
        fetched = fetch_all(cfg)
        watched = watch.result() if watch else {}

    offers: list[tuple[str, list[dict], dict]] = []   # check id, hits, state to store once sent
    for cid, (label, hits, new_state) in watched.items():
        if isinstance(hits, Exception):
            print(f"[{label}] ERROR {type(hits).__name__}: {hits}", file=sys.stderr)
            track_health(f"giveaway:{cid}", label, f"{type(hits).__name__}: {hits}")
            continue
        track_health(f"giveaway:{cid}", label, None)
        print(f"[{label}] {len(hits)} new giveaway hint(s)")
        offers.append((cid, hits, new_state))

    window = (cfg.get("repeat_limit") or {}).get("days", 0) * 86400
    if "recent" not in st:
        # first run with the repeat limit: learn from what was announced and is still on sale
        st["recent"] = {}
        for sid, _, results in fetched:
            for _, items in results:
                for it in ([] if isinstance(items, Exception) else items):
                    at, made = seen.get(it["key"]), it["created"]
                    it = dict(it, kind=classify(it["name"], source_cfg(cfg, sid)))
                    k = repeat_key(it, cfg)
                    if k and at and made and at - made <= max_age and at > st["recent"].get(k, [0])[0]:
                        st["recent"][k] = [at, it["price"]]
    recent: dict = {k: v for k, v in st["recent"].items() if now - v[0] < window}

    for sid, label, results in fetched:
        scfg = source_cfg(cfg, sid)
        rules = rules_id(scfg)
        rules_changed = st["rules"].get(sid) != rules
        failure = None
        for kw, items in results:
            ikey = f"{sid}|{kw}"
            if isinstance(items, sources.SourceUnavailable):
                print(f"[{label}] skipped: {items}")
                break
            if isinstance(items, Exception):
                failure = f"{kw}: {type(items).__name__}: {items}"
                print(f"[{label}] ERROR {failure}", file=sys.stderr)
                break
            first = ikey not in st["initialized"]
            matched = []
            for it in items:
                kind = classify(it["name"], scfg)
                if kind is not None and in_price_range(it, cfg):
                    matched.append(dict(it, kind=kind))
            n_new = 0
            for it in matched:
                if it["key"] in seen:
                    continue
                seen[it["key"]] = int(now)
                if first:
                    startup.setdefault(label, {})[it["key"]] = it
                    continue
                if max_age and it["created"] and now - it["created"] > max_age:
                    continue
                if rules_changed and not it["created"]:
                    # No listing time (ラクマ): right after a rule change we can't tell a new
                    # listing from an old one that only now matches, so just remember it.
                    continue
                n_new += 1
                new_items.setdefault(it["key"], (it, kw))
            if first:
                st["initialized"].add(ikey)
                startup.setdefault(label, {})
            print(f"[{label}] {kw}: {len(items)} results, {len(matched)} match, {n_new} new"
                  + (" (first run: recorded silently)" if first else ""))

        if not failure and results and not isinstance(results[-1][1], Exception):
            st["rules"][sid] = rules

        track_health(sid, label, failure)

    fresh, repeats = drop_repeats(list(new_items.values()), recent, cfg, now)
    for it in repeats:
        print(f"[{it['source']}] repeat, not announced: {fmt_price(it['price'], it.get('currency'))} {it['name'][:60]}")
    ordered = sorted(fresh, key=lambda p: p[0].get("created") or now)

    if dry_run:
        for label, items in startup.items():
            print(f"FIRST RUN {label}: {len(items)} current match(es) would be listed")
            for it in items.values():
                print(f"    {fmt_price(it['price'], it.get('currency'))} {it['name']} {it['url']}")
        for _, hits, _ in offers:
            for h in hits:
                print(f"WOULD ANNOUNCE {h['title']}: {h['detail'][:200]} {h['url']}")
        for it, kw in ordered:
            print(f"WOULD NOTIFY [{it['source']}] {fmt_price(it['price'], it.get('currency'))} {it['name']} {it['url']} ({kw})")
        for title, lines in health_msgs:
            print(f"WOULD ALERT {title}: {lines[0]}")
        print(f"dry run: {len(ordered)} new; state not saved")
        return 0

    # giveaways first: they run out within hours
    for cid, hits, new_state in offers:
        if all([notifier.text(h.get("headline") or "🎁 官方可能在送周边，先到先得！", [f"来源：{h['title']}", "", h["detail"]], h["url"])
                for h in hits]):
            st["giveaways"][cid] = new_state   # otherwise announce again next run

    if startup:
        sections = []
        for label, items in startup.items():
            lst = list(items.values())
            if lst:
                header = f"▸ {label}：现在在售且符合条件 {len(lst)} 件" + (
                    f"（列出前 {STARTUP_LIST_PER_SOURCE} 件）" if len(lst) > STARTUP_LIST_PER_SOURCE else "")
            else:
                header = f"▸ {label}：现在没有符合条件的商品"
            sections.append((header, lst[:STARTUP_LIST_PER_SOURCE]))
        notifier.listing("✅ 已开始监控（之后只推新上架）", sections)

    for it, kw in ordered[:MAX_NOTIFY_PER_RUN]:
        if not notifier.item(it, kw, tz):
            seen.pop(it["key"], None)  # every channel failed -> try again next run
        elif repeat_key(it, cfg):
            recent[repeat_key(it, cfg)] = [int(now), it["price"]]
        time.sleep(0.6)
    if len(ordered) > MAX_NOTIFY_PER_RUN:
        rest = [it for it, _ in ordered[MAX_NOTIFY_PER_RUN:]]
        notifier.listing(f"…另外还有 {len(rest)} 件新上架", [("", rest[:20])])
        recent.update({repeat_key(it, cfg): [int(now), it["price"]] for it in rest if repeat_key(it, cfg)})

    for title, lines in health_msgs:
        notifier.text(title, lines)

    st["recent"] = recent
    save_state(st)
    print(f"done: {len(ordered)} notified, {len(seen)} keys remembered")
    return 0


def preview() -> int:
    """Show current matches (✅) and near misses (✖) for every enabled source."""
    cfg = load_json(CONFIG_PATH, None)
    tz = get_tz(cfg.get("timezone", "Asia/Tokyo"))
    for sid, label, results in fetch_all(cfg):
        scfg = source_cfg(cfg, sid)
        shown = set()
        for kw, items in results:
            if isinstance(items, sources.SourceUnavailable):
                print(f"\n=== {label}: skipped ({items})")
                break
            if isinstance(items, Exception):
                print(f"\n=== {label} · {kw}: ERROR {items}")
                continue
            hits = [it for it in items if passes_filter(it["name"], scfg) and in_price_range(it, cfg)]
            misses = [it for it in items if it not in hits and near_miss(it["name"], cfg)]
            print(f"\n=== {label} · {kw}  ({len(items)} results, {len(hits)} match)")
            for mark, group in (("✅", hits), ("✖ ", misses)):
                for it in group:
                    if it["key"] in shown:
                        continue
                    shown.add(it["key"])
                    ts = fmt_time(it["created"], tz) if it.get("created") else "  --  --:--"
                    print(f"{mark} {ts} {fmt_price(it['price'], it.get('currency')):>10}  {it['name'][:55]}")
    print("\n✅ = would be pushed if newly listed   ✖ = has a brand word but was filtered out")
    return 0


# --------------------------------------------------------------------------- #
# CLI helpers
# --------------------------------------------------------------------------- #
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


def test_notify() -> int:
    n = Notifier()
    if not n.configured:
        print("no notifier configured (set TELEGRAM_* / WHATSAPP_* in .env or env vars)", file=sys.stderr)
        return 2
    cfg = load_json(CONFIG_PATH, {}) or {}
    ok = n.text("🔔 测试消息", ["推送通道工作正常，下一条是商品卡片示例。"])
    sample = {  # a real (already sold) listing, so the card shows a real photo and link
        "key": "m76418342365", "source": "煤炉",
        "name": "【示例·已售出】Claude Code ぬいぐるみ ステッカーセット",
        "price": 4000, "created": int(time.time()) - 180,
        "url": "https://jp.mercari.com/item/m76418342365",
        "photo": "https://static.mercdn.net/item/detail/orig/photos/m76418342365_1.jpg",
    }
    ok = n.item(sample, "Claude ぬいぐるみ", get_tz(cfg.get("timezone", "Asia/Tokyo"))) and ok
    print("sent" if ok else "FAILED (see errors above)")
    return 0 if ok else 1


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


def main() -> int:
    global STATE_PATH
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--dry-run", action="store_true")
    ap.add_argument("--preview", action="store_true")
    ap.add_argument("--test-notify", action="store_true")
    ap.add_argument("--chat-id", action="store_true")
    ap.add_argument("--state", help="state file path (default: state/seen.json)")
    args = ap.parse_args()
    load_dotenv(os.path.join(ROOT, ".env"))
    if args.state:
        STATE_PATH = os.path.abspath(args.state)
    if args.preview:
        return preview()
    if args.chat_id:
        return print_chat_ids()
    if args.test_notify:
        return test_notify()
    return run(args.dry_run)


if __name__ == "__main__":
    sys.exit(main())
