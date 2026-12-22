"""First-hand giveaways: watch official pages for free Claude stickers/swag.

The marketplace sources only see resales. These few public pages are where a giveaway
shows up first (the Dec 2026 holiday stickers were on the help center hours before they
ran out). check() returns what is new since the last run; the caller sends and stores it.
"""
from __future__ import annotations

import hashlib
import html
import json
import re
import time
import urllib.parse

from sources import http_get

HELP = "https://support.claude.com"
HELP_QUERIES = ["sticker", "swag", "free merch"]
HELP_COLLECTIONS = ["/en/collections/4078531-claude", "/en/collections/14445694-claude-code"]
HELP_DELAY = 1.0           # robots.txt: Crawl-delay: 1
MAX_ARTICLE_FETCHES = 8    # per run; the rest wait for the next one
CHANGELOG = "https://raw.githubusercontent.com/anthropics/claude-code/main/CHANGELOG.md"
CHANGELOG_PAGE = "https://github.com/anthropics/claude-code/blob/main/CHANGELOG.md"
COMMANDS = "https://code.claude.com/docs/en/commands.md"
COMMANDS_PAGE = "https://code.claude.com/docs/en/commands"
ILFT_FEED = "https://ilft.com/feed"
# claude.dev hides free Clawd plushies and stickers behind commands in its terminal page.
# The page itself reads this file to choose between the claim form and "All claimed for now".
DEV_TERMINAL = "https://claude.dev/terminal/"
DEV_STATUS = "https://claude.dev/terminal/swag-status.json"

_ITEM = (r"(?:stickers?|swag|merch(?:andise)?|t-?shirts?|hoodies?|plush(?:ies?)?|tote bags?|enamel pins?"
         r"|keycaps?|baseball caps?|goodies)")
_ACT = (r"(?:free|claim|giveaway|while supplies last|ships?|shipping|limited[- ]edition|order by|redeem)")
OFFER = re.compile(rf"\b{_ACT}\b[^.]{{0,90}}\b{_ITEM}\b|\b{_ITEM}\b[^.]{{0,90}}\b{_ACT}\b", re.I)
MENTION = re.compile(r"\b(?:stickers?|swag|merch(?:andise)?)\b", re.I)
BRAND = re.compile(r"\b(?:claude|anthropic)\b", re.I)


def _digest(s: str) -> str:
    return hashlib.sha1(s.encode()).hexdigest()[:12]


def _text(page: str) -> str:
    m = re.search(r"<article\b.*?</article>", page, re.S)
    page = re.sub(r"<(script|style|svg)[^>]*>.*?</\1>", " ", m.group(0) if m else page, flags=re.S)
    return " ".join(html.unescape(re.sub(r"<[^>]+>", " ", page)).split())


def _around(text: str, m: re.Match, before: int = 80, after: int = 260) -> str:
    return text[max(0, m.start() - before):m.end() + after].strip()


def _hit(title: str, detail: str, url: str, headline: str | None = None) -> dict:
    return {"title": title, "detail": detail[:420], "url": url, "headline": headline}


def _get(url: str) -> str:
    return http_get(url, headers={"User-Agent": "Mozilla/5.0 (compatible; merwatch/1.0)"})


def _help_center(known: dict, first: bool) -> tuple[list[dict], dict]:
    """New articles, or known ones whose search excerpt changed, that describe an offer.
    (The sitemap is no use: it lagged the holiday article by more than a day.)"""
    found: dict[str, tuple[str, str]] = {}   # article id -> (path, excerpt digest or "")
    for i, path in enumerate([f"/en/search?q={urllib.parse.quote(q)}" for q in HELP_QUERIES] + HELP_COLLECTIONS):
        if i:
            time.sleep(HELP_DELAY)
        page = html.unescape(_get(HELP + path)).replace('\\"', '"')
        is_search, pos = path.startswith("/en/search"), 0
        n = 0
        for m in re.finditer(r"/en/articles/(\d+)-[a-z0-9-]+", page):
            n += 1
            aid = m.group(1)
            excerpt = "".join(re.findall(r'"text":"([^"]*)"', page[pos:m.start()])) if is_search else ""
            pos = m.end()
            if aid not in found or (excerpt and not found[aid][1]):
                found[aid] = (m.group(0), _digest(f"{path}|{excerpt}") if excerpt else "")
        if not n:
            raise RuntimeError(f"help center layout changed: no articles on {path}")
    if first:
        return [], {aid: d for aid, (_, d) in found.items()}
    state, hits, fetched = dict(known), [], 0
    for aid, (path, digest) in found.items():
        if aid in known and (not digest or known[aid] == digest):
            continue
        if fetched >= MAX_ARTICLE_FETCHES:
            break
        time.sleep(HELP_DELAY)
        fetched += 1
        text = _text(_get(HELP + path))
        state[aid] = digest or known.get(aid, "")
        m = OFFER.search(text)
        # remember the offer wording, so unrelated edits to the article don't alert again
        offer = _digest(m.group(0)) if m else ""
        if m and known.get(f"{aid}:offer") != offer:
            hits.append(_hit("Claude 官方帮助中心", _around(text, m), HELP + path))
        if m:
            state[f"{aid}:offer"] = offer
    return hits, state


def _lines(known: dict, first: bool, lines: list[str], title: str, url: str) -> tuple[list[dict], dict]:
    cur = {_digest(l): 1 for l in lines}
    hits = [] if first else [_hit(title, l, url) for l in lines if _digest(l) not in known]
    return hits, {**known, **cur}


def _changelog(known: dict, first: bool) -> tuple[list[dict], dict]:
    page = http_get(CHANGELOG, headers={"Range": "bytes=0-30000"})   # newest releases are on top
    if "## " not in page:
        raise RuntimeError("changelog layout changed")
    lines = [l.strip("- ").strip() for l in page.splitlines() if MENTION.search(l)]
    return _lines(known, first, lines, "Claude Code 更新日志", CHANGELOG_PAGE)


def _commands(known: dict, first: bool) -> tuple[list[dict], dict]:
    page = _get(COMMANDS)
    if "/compact" not in page:
        raise RuntimeError("commands page layout changed")
    lines = [" ".join(l.strip("| ").split()) for l in page.splitlines() if MENTION.search(l)]
    return _lines(known, first, lines, "Claude Code 命令文档", COMMANDS_PAGE)


def _ilft(known: dict, first: bool) -> tuple[list[dict], dict]:
    page = _get(ILFT_FEED)
    items = re.findall(r"<item\b.*?</item>", page, re.S)
    if not items:
        raise RuntimeError("ILFT feed is empty")
    hits, state = [], dict(known)
    for it in items:
        def tag(name):
            m = re.search(rf"<{name}\b[^>]*>(.*?)</{name}>", it, re.S)
            # feeds escape their HTML, so strip once to decode it and once more to drop the tags
            return _text(_text((m.group(1) if m else "").replace("<![CDATA[", "").replace("]]>", "")))
        title, link = tag("title"), tag("link").split("?")[0]
        if BRAND.search(title) and link not in known:
            state[link] = 1
            if not first:
                hits.append(_hit("ILFT 免费活动", f"{title}。{tag('description')}", link))
    return hits, state


def _claude_dev(known: dict, first: bool) -> tuple[list[dict], dict]:
    """Items that can be claimed right now and could not at the last look. Unlike the other
    checks this one also speaks up on its first run: "available" is news in itself."""
    off = json.loads(_get(DEV_STATUS)).get("off")
    if not isinstance(off, list):
        raise RuntimeError("claude.dev swag status has a new format")
    page = _get(DEV_TERMINAL).replace('\\"', '"')
    roster = {i: (cmd, name) for i, cmd, name in
              re.findall(r'"id":"([\w-]+)","command":"(/[\w-]+)","name":"([^"]+)"', page)}
    if not roster:
        raise RuntimeError("claude.dev layout changed: no swag list on the terminal page")
    hits, state = [], {}
    # ids that were off before count too: seasonal ones may never be in the list
    for item in sorted(set(roster) | set(off) | set(known)):
        state[item] = "off" if item in off else "on" if item in roster or item in known else "off"
        if state[item] == "on" and known.get(item) != "on":
            if item in roster:
                cmd, name = roster[item]
                hits.append(_hit("claude.dev", f"{name} 现在可以领了。打开下面的网页，在底部输入 {cmd} 回车，填地址。",
                                 DEV_TERMINAL, f"🧸 快去领：{name} 开放了！"))
            else:  # not on the page's own list, so we only know it is no longer marked as gone
                hits.append(_hit("claude.dev", f"「{item}」不再标记为已领完，可能开放了。打开下面的网页，"
                                 f"在底部输入 /{item} 或 /help 看看。", DEV_TERMINAL))
    return hits, state


CHECKS = {
    "claude_dev": ("claude.dev", _claude_dev),
    "help": ("官方帮助中心", _help_center),
    "changelog": ("Claude Code 更新日志", _changelog),
    "commands": ("Claude Code 命令文档", _commands),
    "ilft": ("ILFT", _ilft),
}


def check(state: dict) -> dict[str, tuple[str, list[dict] | Exception, dict]]:
    """Run every check. Returns {id: (label, hits or the exception, new state)}.
    A source seen for the first time is only recorded, never announced."""
    out = {}
    for cid, (label, fn) in CHECKS.items():
        known = state.get(cid)
        try:
            hits, new = fn(known or {}, known is None)
            out[cid] = (label, hits, new)
        except Exception as e:  # noqa: BLE001  one broken page must not stop the others
            out[cid] = (label, e, known)
    return out
