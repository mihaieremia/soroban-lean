#!/usr/bin/env python3
"""Check hand-copied Rust stand-ins against production source items.

Supports JSON config manifests (`standins.json`) with three check kinds:
  - verbatim: stand-in item body matches production item body (ignoring comments/attrs/whitespace)
  - subset: every struct field / enum variant in the stand-in exists in production
  - pinned: production item's SHA-256 prefix matches a reviewed pin hash

Usage:
  python3 check_standins.py --root /path/to/repo --config verification/standins.json
"""
import argparse
import hashlib
import json
import pathlib
import re
import sys


def _char_literal_end(text: str, i: int):
    """If `text[i:]` starts with a Rust char literal (not a lifetime), return its end index."""
    n = len(text)
    if i + 2 < n and text[i + 1] == "\\":
        j = i + 3
        while j < n and text[j] != "'":
            j += 1
        return j + 1 if j < n else None
    if i + 2 < n and text[i + 1] != "'" and text[i + 2] == "'":
        return i + 3
    return None


def strip(text: str) -> str:
    """Removes comments and attributes; keeps string and char literals intact."""
    out, i, n = [], 0, len(text)
    while i < n:
        c = text[i]
        if text.startswith("//", i):
            i = text.find("\n", i)
            i = n if i < 0 else i
        elif text.startswith("/*", i):
            end = text.find("*/", i + 2)
            i = n if end < 0 else end + 2
        elif c == '"':
            j = i + 1
            while j < n and text[j] != '"':
                j += 2 if text[j] == "\\" else 1
            j = min(j + 1, n)
            out.append(text[i:j])
            i = j
        elif c == "'" and (char_end := _char_literal_end(text, i)) is not None:
            out.append(text[i:char_end])
            i = char_end
        elif text.startswith("#[", i):
            depth, j = 0, i + 1
            while j < n:
                depth += text[j] == "["
                depth -= text[j] == "]"
                j += 1
                if depth == 0:
                    break
            i = j
        else:
            out.append(c)
            i += 1
    return "".join(out)


def squash(text: str) -> str:
    return re.sub(r"\s+", "", text)


def block(text: str, start: int) -> str:
    """The item starting at `start`: up to its matching `}` or a top-level `;`."""
    depth, i, n = 0, start, len(text)
    while i < n:
        c = text[i]
        if c == '"':
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
        elif c == "'" and (char_end := _char_literal_end(text, i)) is not None:
            i = char_end
            continue
        elif c in "{([":
            depth += 1
        elif c in "})]":
            depth -= 1
            if depth == 0 and c == "}":
                return text[start : i + 1]
        elif c == ";" and depth == 0:
            return text[start : i + 1]
        i += 1
    return text[start:n]


def find(text: str, selector: str):
    """Locates an item in comment-stripped text. `impl H :: fn f` selects a method."""
    if " :: " in selector:
        outer, inner = selector.split(" :: ")
        body = find(text, outer)
        return None if body is None else find(body[body.index("{") + 1 :], inner)
    kind, name = selector.split(" ", 1)
    if kind == "impl":
        tokens = re.findall(r"\w+|[^\w\s]", name)
        pattern = r"\bimpl(?:\s*<[^>]*>)?\s+" + r"\s*".join(re.escape(t) for t in tokens) + r"\s*\{"
    else:
        pattern = rf"\b{kind}\s+{re.escape(name)}\b"
    hits = [m.start() for m in re.finditer(pattern, text)]
    return block(text, hits[0]) if len(hits) == 1 else None


def load(root: pathlib.Path, path: str) -> str:
    return strip((root / path).read_text())


def production(root: pathlib.Path, paths, selector):
    found = [(p, item) for p in paths if (item := find(load(root, p), selector)) is not None]
    return found[0] if len(found) == 1 else (None, None)


def members(item: str):
    """Fields / variants of a struct or enum body, normalised, without visibility."""
    body = item[item.index("{") + 1 : item.rindex("}")]
    parts, depth, cur = [], 0, []
    for c in body:
        depth += c in "<([{"
        depth -= c in ">)]}"
        if c == "," and depth == 0:
            parts.append("".join(cur))
            cur = []
        else:
            cur.append(c)
    parts.append("".join(cur))
    return {re.sub(r"^pub(\([a-z]+\))?", "", squash(p)) for p in parts if squash(p)}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=pathlib.Path, required=True, help="Repository root")
    parser.add_argument("--config", type=pathlib.Path, required=True, help="Stand-in manifest JSON")
    args = parser.parse_args()

    root = args.root.resolve()
    cfg = json.loads(args.config.read_text())
    errors, checked = [], 0

    for subset, entries in ((False, cfg.get("verbatim", [])), (True, cfg.get("subset", []))):
        for entry in entries:
            standin = entry["standin"]
            prods = entry["production"]
            selectors = entry["items"]
            mine_text = load(root, standin)
            for sel in selectors:
                checked += 1
                mine = find(mine_text, sel)
                where, theirs = production(root, prods, sel)
                if mine is None:
                    errors.append(f"{standin}: `{sel}` not found (or not unique) in the stand-in")
                elif theirs is None:
                    errors.append(f"{standin}: `{sel}` not found (or not unique) in {', '.join(prods)}")
                elif subset:
                    extra = members(mine) - members(theirs)
                    if extra:
                        errors.append(
                            f"{standin}: `{sel}` has members production ({where}) lacks: {sorted(extra)}"
                        )
                elif squash(mine) != squash(theirs):
                    errors.append(f"{standin}: `{sel}` differs from production ({where})")

    for entry in cfg.get("pinned", []):
        prod, sel, pinned = entry["production"], entry["item"], entry["sha256"]
        checked += 1
        item = find(load(root, prod), sel)
        if item is None:
            errors.append(f"{prod}: `{sel}` not found (or not unique)")
            continue
        digest = hashlib.sha256(squash(item).encode()).hexdigest()[:16]
        if digest != pinned:
            errors.append(
                f"{prod}: `{sel}` changed (hash {digest}, pinned {pinned or 'none'}). "
                f"Re-read its stand-in against the new production code, then pin {digest}."
            )

    for e in errors:
        print(f"check_standins: {e}", file=sys.stderr)
    print(f"check_standins: {checked} items checked, {len(errors)} mismatches")
    return 1 if errors else 0


if __name__ == "__main__":
    raise SystemExit(main())
