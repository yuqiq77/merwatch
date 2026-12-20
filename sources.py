"""Marketplace adapters.

Every search function takes (keyword, cfg) and returns a list of normalized items:

    key      de-duplication id. Mercari keeps its raw id (compatible with old state);
             others are prefixed. Yahoo!フリマ items also show up in Yahoo!オークション
             search with the same id, so both Yahoo sources share the "yahoo:" prefix.
    source   label shown in notifications
    name     listing title
    price    number; JPY unless `currency` says otherwise
    currency optional ISO code (eBay: USD/EUR/...); missing means JPY
    created  listing time (unix seconds), 0 if the site does not expose it
    url      item page
    photo    image URL or None
    auction  optional {"bids": int, "buy_now": number, "end": unix} for real auctions
    ship_from optional country code the item ships from (eBay)

A search function raises SourceError when the site fails, or SourceUnavailable
when the source is switched on but cannot run yet (e.g. eBay keys not set);
the latter is skipped quietly instead of triggering failure alerts.
"""
from __future__ import annotations

import base64
import html
import http.client
import json
import os
import re
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
from datetime import datetime

from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.asymmetric.utils import decode_dss_signature

UA = (
    "Mozilla/5.0 (Macintosh; Intel Mac OS X 10_15_7) AppleWebKit/537.36 "
    "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"
)


class SourceError(RuntimeError):
    pass


class SourceUnavailable(SourceError):
    """Switched on but not runnable yet (e.g. missing API keys): skip without alerting."""


# --------------------------------------------------------------------------- #
# helpers
# --------------------------------------------------------------------------- #
def http_get(url: str, *, attempts: int = 2, timeout: int = 15,
             not_found_ok: bool = False, headers: dict | None = None) -> str | None:
    last: Exception | None = None
    for attempt in range(attempts):
        req = urllib.request.Request(url, headers={
            "User-Agent": UA,
            "Accept": "text/html,application/xhtml+xml,application/json;q=0.9,*/*;q=0.8",
            "Accept-Language": "ja,en;q=0.8",
            **(headers or {}),
        })
        try:
            with urllib.request.urlopen(req, timeout=timeout) as r:
                return r.read().decode("utf-8", errors="replace")
        except urllib.error.HTTPError as e:
            if e.code == 404 and not_found_ok:
                return None
            body = e.read()[:300].decode("utf-8", errors="replace")
            # API errors come back as JSON and are worth showing; HTML error pages are not
            last = SourceError(f"HTTP {e.code}" + (f": {body}" if body.lstrip().startswith("{") else ""))
            if e.code < 500 and e.code != 429:
                break
        except (OSError, http.client.HTTPException) as e:  # timeouts, resets, DNS
            last = e
        time.sleep(2 * (attempt + 1))
    host = urllib.parse.urlsplit(url).netloc
    raise SourceError(f"{host}: {last}")


def _next_data(page: str) -> dict:
    m = re.search(r'<script id="__NEXT_DATA__"[^>]*>(.*?)</script>', page, re.S)
    if not m:
        raise SourceError("page layout changed: __NEXT_DATA__ not found")
    return json.loads(m.group(1))


def _dig(data: dict, *paths: str):
    """Return the first dotted path that exists, else raise a layout error."""
    for path in paths:
        cur = data
        try:
            for part in path.split("."):
                cur = cur[part]
            return cur
        except (KeyError, TypeError):
            continue
    raise SourceError(f"page layout changed: none of {paths} found")


def _iso_ts(s: str | None) -> int:
    if not s:
        return 0
    # Python 3.9's fromisoformat rejects a trailing "Z" and some fraction lengths
    s = re.sub(r"\.\d+", "", s.strip())
    if s.endswith("Z"):
        s = s[:-1] + "+00:00"
    try:
        return int(datetime.fromisoformat(s).timestamp())
    except ValueError:
        return 0


def _clean(s: str) -> str:
    return " ".join(html.unescape(re.sub(r"<[^>]+>", "", s)).split())


# --------------------------------------------------------------------------- #
# Mercari (official web API, DPoP-signed)
# --------------------------------------------------------------------------- #
def _b64u(b: bytes) -> str:
    return base64.urlsafe_b64encode(b).rstrip(b"=").decode()


class Mercari:
    SEARCH_URL = "https://api.mercari.jp/v2/entities:search"

    def __init__(self) -> None:
        self._key = ec.generate_private_key(ec.SECP256R1())
        n = self._key.public_key().public_numbers()
        self._jwk = {"crv": "P-256", "kty": "EC",
                     "x": _b64u(n.x.to_bytes(32, "big")), "y": _b64u(n.y.to_bytes(32, "big"))}

    def dpop(self, url: str, method: str) -> str:
        header = {"typ": "dpop+jwt", "alg": "ES256", "jwk": self._jwk}
        payload = {"iat": int(time.time()), "jti": str(uuid.uuid4()), "htu": url,
                   "htm": method, "uuid": str(uuid.uuid4())}
        signing_input = (_b64u(json.dumps(header, separators=(",", ":")).encode()) + "."
                         + _b64u(json.dumps(payload, separators=(",", ":")).encode()))
        r, s = decode_dss_signature(self._key.sign(signing_input.encode(), ec.ECDSA(hashes.SHA256())))
        return signing_input + "." + _b64u(r.to_bytes(32, "big") + s.to_bytes(32, "big"))

    def search(self, keyword: str, *, exclude: str = "", price_min: int = 0,
               price_max: int = 0, page_size: int = 120) -> list[dict]:
        body = {
            "userId": "", "pageSize": page_size, "pageToken": "",
            "searchSessionId": uuid.uuid4().hex,
            "indexRouting": "INDEX_ROUTING_UNSPECIFIED", "thumbnailTypes": [],
            "searchCondition": {
                "keyword": keyword, "excludeKeyword": exclude,
                "sort": "SORT_CREATED_TIME", "order": "ORDER_DESC",
                "status": ["STATUS_ON_SALE"],
                "sizeId": [], "categoryId": [], "brandId": [], "sellerId": [],
                "priceMin": price_min, "priceMax": price_max,
                "itemConditionId": [], "shippingPayerId": [], "shippingFromArea": [],
                "shippingMethod": [], "colorId": [], "hasCoupon": False,
                "attributes": [], "itemTypes": [], "skuIds": [],
            },
            "defaultDatasets": ["DATASET_TYPE_MERCARI", "DATASET_TYPE_BEYOND"],
            "serviceFrom": "suruga", "withItemBrand": True, "withItemSize": False,
            "withItemPromotions": True, "withItemSizes": True, "withShopname": False,
        }
        last: Exception | None = None
        for attempt in range(3):
            req = urllib.request.Request(
                self.SEARCH_URL, data=json.dumps(body).encode(), method="POST",
                headers={"DPoP": self.dpop(self.SEARCH_URL, "POST"), "X-Platform": "web",
                         "Accept": "application/json", "Content-Type": "application/json",
                         "User-Agent": UA})
            try:
                with urllib.request.urlopen(req, timeout=20) as resp:
                    return json.load(resp).get("items", [])
            except urllib.error.HTTPError as e:
                last = SourceError(f"HTTP {e.code}: {e.read()[:200].decode(errors='replace')}")
                if e.code < 500 and e.code != 429:
                    break
            except (OSError, http.client.HTTPException) as e:
                last = e
            time.sleep(2 * (attempt + 1))
        raise SourceError(f"api.mercari.jp: {last}")


_mercari: Mercari | None = None


def search_mercari(keyword: str, cfg: dict) -> list[dict]:
    global _mercari
    _mercari = _mercari or Mercari()
    raw = _mercari.search(keyword, exclude=cfg.get("exclude_keyword", ""),
                          price_min=int(cfg.get("price_min") or 0),
                          price_max=int(cfg.get("price_max") or 0))
    out = []
    for it in raw:
        iid = it.get("id")
        if not iid:
            continue
        shop = it.get("itemType") == "ITEM_TYPE_BEYOND"
        if shop:
            url = f"https://jp.mercari.com/shops/product/{iid}"
            photo = (it.get("thumbnails") or [None])[0]
        else:
            url = f"https://jp.mercari.com/item/{iid}"
            # full-size JPEG; search thumbnails are webp, which Telegram rejects
            photo = f"https://static.mercdn.net/item/detail/orig/photos/{iid}_1.jpg"
        out.append({"key": iid, "source": "煤炉 Shops" if shop else "煤炉",
                    "name": it.get("name", ""), "price": int(it.get("price") or 0),
                    "created": int(it.get("created") or 0), "url": url, "photo": photo})
    return out


# --------------------------------------------------------------------------- #
# ラクマ (fril.jp) — server-rendered HTML
# --------------------------------------------------------------------------- #
def search_rakuma(keyword: str, cfg: dict) -> list[dict]:
    q = urllib.parse.urlencode({"query": keyword, "sort": "created_at", "order": "desc",
                                "transaction": "selling"})
    page = http_get(f"https://fril.jp/s?{q}")
    if "search_result" not in page:
        raise SourceError("page layout changed: search_result marker not found")
    blocks = page.split('class="item-box"')[1:]
    out = []
    for blk in blocks:
        m_url = re.search(r"https://item\.fril\.jp/([0-9a-f]{16,})", blk)
        m_name = re.search(r'class="item-box__item-name">\s*<a[^>]*>(.*?)</a>', blk, re.S)
        if not (m_url and m_name):
            continue
        m_price = re.search(r'item-box__item-price">.*?data-content="(\d+)"', blk, re.S)
        m_img = (re.search(r'data-original="(https://img\.fril\.jp/[^"]+)"', blk)
                 or re.search(r'<img src="(https://img\.fril\.jp/[^"]+)"', blk))
        out.append({
            "key": f"rakuma:{m_url.group(1)}", "source": "ラクマ",
            "name": _clean(m_name.group(1)),
            "price": int(m_price.group(1)) if m_price else 0,
            "created": 0,  # not shown in search results
            "url": m_url.group(0),
            "photo": m_img.group(1).replace("/m/", "/l/") if m_img else None,
        })
    if blocks and not out:
        raise SourceError("page layout changed: item boxes found but none parsed")
    return out


# --------------------------------------------------------------------------- #
# Yahoo!フリマ / Yahoo!オークション — Next.js pages with embedded JSON
# --------------------------------------------------------------------------- #
def _yahoo_full_image(u: str | None) -> str | None:
    if not u:
        return None
    m = re.match(r"https://auc-pctr\.c\.yimg\.jp/i/(auctions\.c\.yimg\.jp/[^?]+)", u)
    return "https://" + m.group(1) if m else u


def search_yahoo_flea(keyword: str, cfg: dict) -> list[dict]:
    url = ("https://paypayfleamarket.yahoo.co.jp/search/" + urllib.parse.quote(keyword, safe="")
           + "?" + urllib.parse.urlencode({"sort": "openTime", "order": "desc"}))
    page = http_get(url, not_found_ok=True)
    if page is None:
        return []  # 404 = no hits (the page then shows unrelated recommendations)
    items = _dig(_next_data(page), "props.initialState.searchState.search.result.items")
    out = []
    for it in items:
        if it.get("itemStatus", "OPEN") != "OPEN":
            continue
        iid = it["id"]
        out.append({"key": f"yahoo:{iid}", "source": "Yahoo!フリマ",
                    "name": it.get("title", ""), "price": int(it.get("price") or 0),
                    "created": _iso_ts(it.get("openTime")),
                    "url": f"https://paypayfleamarket.yahoo.co.jp/item/{iid}",
                    "photo": _yahoo_full_image(it.get("thumbnailImageUrl"))})
    return out


def search_yahoo_auction(keyword: str, cfg: dict) -> list[dict]:
    q = urllib.parse.urlencode({"p": keyword, "va": keyword, "s1": "new", "o1": "d", "n": 100})
    page = http_get("https://auctions.yahoo.co.jp/search/search?" + q)
    listing = _dig(_next_data(page),
                   "props.pageProps.initialState.search.items.listing",
                   "props.initialState.search.items.listing")
    out = []
    for it in listing.get("items") or []:
        aid = it.get("auctionId")
        if not aid:
            continue
        flea = bool(it.get("isFleamarketItem"))
        item = {
            "key": f"yahoo:{aid}",
            "source": "Yahoo!フリマ" if flea else "Yahoo!オークション",
            "name": it.get("title", ""), "price": int(it.get("price") or 0),
            "created": _iso_ts(it.get("startTime")),
            "url": (f"https://paypayfleamarket.yahoo.co.jp/item/{aid}" if flea
                    else f"https://auctions.yahoo.co.jp/jp/auction/{aid}"),
            "photo": _yahoo_full_image(it.get("imageUrl")),
        }
        if not flea and not it.get("isFixedPrice"):
            item["auction"] = {"bids": int(it.get("bidCount") or 0),
                               "buy_now": int(it.get("buyNowPrice") or 0),
                               "end": _iso_ts(it.get("endTime"))}
        out.append(item)
    return out


# --------------------------------------------------------------------------- #
# eBay — official Browse API. Needs a (free) developer production keyset:
# EBAY_CLIENT_ID / EBAY_CLIENT_SECRET. Without them the source is skipped.
# --------------------------------------------------------------------------- #
EBAY_TOKEN_URL = "https://api.ebay.com/identity/v1/oauth2/token"
EBAY_SEARCH_URL = "https://api.ebay.com/buy/browse/v1/item_summary/search"
_ebay_token: tuple[str, float] | None = None
_EBAY_SITE_LABELS = {"EBAY_US": "eBay US", "EBAY_GB": "eBay UK", "EBAY_DE": "eBay DE", "EBAY_CH": "eBay CH",
                     "EBAY_CA": "eBay CA", "EBAY_AU": "eBay AU", "EBAY_FR": "eBay FR", "EBAY_IT": "eBay IT"}


def _ebay_cfg(cfg: dict) -> dict:
    v = (cfg.get("sources") or {}).get("ebay")
    return v if isinstance(v, dict) else {}


def _ebay_access_token() -> str:
    """Application token (client-credentials grant), cached for its ~2h lifetime."""
    global _ebay_token
    if _ebay_token and _ebay_token[1] > time.time() + 60:
        return _ebay_token[0]
    cid = os.environ.get("EBAY_CLIENT_ID", "").strip()
    secret = os.environ.get("EBAY_CLIENT_SECRET", "").strip()
    if not (cid and secret):
        raise SourceUnavailable("EBAY_CLIENT_ID / EBAY_CLIENT_SECRET not set")
    req = urllib.request.Request(
        EBAY_TOKEN_URL, method="POST",
        data=urllib.parse.urlencode({"grant_type": "client_credentials",
                                     "scope": "https://api.ebay.com/oauth/api_scope"}).encode(),
        headers={"Authorization": "Basic " + base64.b64encode(f"{cid}:{secret}".encode()).decode(),
                 "Content-Type": "application/x-www-form-urlencoded"})
    try:
        with urllib.request.urlopen(req, timeout=20) as r:
            data = json.load(r)
    except urllib.error.HTTPError as e:
        body = e.read()[:200].decode(errors="replace")
        hint = (" — keyset not enabled yet (Marketplace Account Deletion step) or App ID / Cert ID mismatch"
                if "invalid_client" in body else "")
        raise SourceError(f"eBay token: HTTP {e.code}: {body}{hint}")
    except (OSError, http.client.HTTPException, ValueError) as e:
        raise SourceError(f"eBay token: {type(e).__name__}: {e}")
    _ebay_token = (data["access_token"], time.time() + int(data.get("expires_in") or 7200))
    return _ebay_token[0]


def _ebay_money(m: dict | None) -> tuple[float, str]:
    if not m or m.get("value") is None:
        return 0.0, "USD"
    return float(m["value"]), m.get("currency") or "USD"


def search_ebay(keyword: str, cfg: dict) -> list[dict]:
    """Search each configured eBay site (e.g. US + UK: European sellers are invisible on
    the US site). With deliver_to set, keep only items that quote shipping to that
    country — the deliveryCountry filter alone lets non-shippers through."""
    ecfg = _ebay_cfg(cfg)
    token = _ebay_access_token()
    sites = ecfg.get("marketplaces") or [ecfg.get("marketplace", "EBAY_US")]
    dest = ecfg.get("deliver_to")
    merged: dict[str, dict] = {}
    for site in sites:
        params = {"q": keyword, "sort": "newlyListed", "limit": 200}  # API max
        headers = {"Authorization": f"Bearer {token}", "X-EBAY-C-MARKETPLACE-ID": site,
                   "Accept": "application/json"}
        if dest:
            params["filter"] = f"deliveryCountry:{dest}"
            # makes shippingOptions describe delivery to `dest` (absent = doesn't ship there)
            headers["X-EBAY-C-ENDUSERCTX"] = f"contextualLocation=country%3D{dest}"
        try:
            data = json.loads(http_get(EBAY_SEARCH_URL + "?" + urllib.parse.urlencode(params), headers=headers))
        except ValueError:
            raise SourceError(f"eBay {site}: response is not JSON")
        for it in data.get("itemSummaries") or []:
            if dest and not it.get("shippingOptions"):
                continue
            lid = it.get("legacyItemId") or it.get("itemId")
            # same listing on both sites: keep the copy from its home site (native currency)
            if lid not in merged or it.get("listingMarketplaceId") == site:
                merged[lid] = it
    return _ebay_normalize(list(merged.values()), ecfg)


def _ebay_normalize(summaries: list[dict], ecfg: dict) -> list[dict]:
    # eBay-only noise control: whole categories (books, music, trading cards, ...) and sellers
    # exact names: the list includes parent categories, so "Books & Magazines" covers its
    # children, while "Books" alone won't knock out "Notebooks & Writing Pads"
    bad_cats = {c.lower() for c in ecfg.get("exclude_categories", [])}
    bad_sellers = {s.lower() for s in ecfg.get("exclude_sellers", [])}
    out = []
    for it in summaries:
        cats = [(c.get("categoryName") or "") for c in (it.get("categories") or [])]
        if any(c.lower() in bad_cats for c in cats):
            continue
        seller = ((it.get("seller") or {}).get("username") or "")
        if seller.lower() in bad_sellers:
            continue
        # prefer the classic numeric id ("v1|123|0" -> "123"): stable key and a working /itm/ link
        m_id = re.match(r"v1\|(\d+)\|", it.get("itemId") or "")
        iid = it.get("legacyItemId") or (m_id.group(1) if m_id else it.get("itemId"))
        if not iid:
            continue
        options = it.get("buyingOptions") or []
        price, cur = _ebay_money(it.get("price"))
        img = (it.get("image") or {}).get("imageUrl")
        item = {
            "key": f"ebay:{iid}",
            "source": _EBAY_SITE_LABELS.get(it.get("listingMarketplaceId"), "eBay"),
            "name": it.get("title", ""), "price": price, "currency": cur,
            "created": _iso_ts(it.get("itemCreationDate") or it.get("itemOriginDate")),
            "url": (it.get("itemWebUrl") or f"https://www.ebay.com/itm/{iid}").split("?")[0],
            # search thumbnails are small; eBay serves the same image at other sizes
            "photo": re.sub(r"/s-l\d+\.", "/s-l1600.", img) if img else None,
            "ship_from": (it.get("itemLocation") or {}).get("country"),
            "seller": seller,
            "categories": cats,
        }
        if "AUCTION" in options:
            bid, bid_cur = _ebay_money(it.get("currentBidPrice")) if it.get("currentBidPrice") else (price, cur)
            item["price"], item["currency"] = bid, bid_cur
            item["auction"] = {
                "bids": int(it.get("bidCount") or 0),
                # with an auction + Buy It Now listing, `price` is the BIN price
                "buy_now": price if ("FIXED_PRICE" in options and it.get("currentBidPrice")) else 0,
                "end": _iso_ts(it.get("itemEndDate")),
            }
        out.append(item)
    return out


# id -> (label, search function). Order = order of checking and of startup summary.
SOURCES = {
    "mercari": ("煤炉", search_mercari),
    "rakuma": ("ラクマ", search_rakuma),
    "yahoo_flea": ("Yahoo!フリマ", search_yahoo_flea),
    "yahoo_auction": ("Yahoo!オークション", search_yahoo_auction),
    "ebay": ("eBay", search_ebay),
}
