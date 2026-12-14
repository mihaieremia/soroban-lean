"""Cross-check the workspace and isolated native extractions before proof search.

This checks translation consistency. Both outputs still trust Charon and Aeneas.
"""
from hashlib import sha256
from pathlib import Path
import re

from . import diverging_calls
from .execution import CheckError, require, write_json
from .extraction import source_inventory


def _declarations(path):
    """Read the fixed Aeneas format separately from the line-based source linker."""
    namespace = None
    source = None
    current = None
    definitions = []
    for line in path.read_text().splitlines():
        # A generated top-level declaration ends at another command or doc comment.
        if current and line and not line.startswith(" "):
            current = None
        if current:
            current.append(line)
        if line.startswith("namespace "):
            namespace = line.split()[1]
        elif line.startswith("end "):
            namespace = None
        elif line.startswith("/--"):
            source = None
        elif line.startswith("    Source: "):
            match = re.fullmatch(r"    Source: '([^']+)', lines (\d+):(\d+)-(\d+):(\d+)(?: -/)?", line)
            source = (match[1], *map(int, match.groups()[1:])) if match else None
        elif line == "def" or line.startswith("def "):
            # The declaration name may be printed on the following line.
            current = [namespace, source, line]
            definitions.append(current)
            source = None
    entries = {}
    for namespace, span, *lines in definitions:
        text = "\n".join(lines).rstrip()
        match = re.match(r"def\s+([\w.]+)\b", text)
        if match and namespace and span and ":=" in text:
            name = namespace + "." + match[1]
            entries.setdefault(span, []).append((name, sha256(text.encode()).hexdigest()))
    return entries


def _snapshot(funs, origin, root, *, scan):
    entries = _declarations(funs)
    diverging_calls.recorded(funs.parent.parent / "contract.llbc")
    functions = source_inventory(funs.parent.parent / "contract.llbc", scan_metadata=True)
    by_id = {fn["id"]: fn for fn in functions}
    require(len(by_id) == len(functions), "duplicate LLBC function")
    roots = [f for f in functions if f["local"] and f["public"] and f["path"] == origin["rust"]
             and f["span"] == origin["span"] and f["file"] == origin["file"]]
    require(len(roots) == 1, "review found no unique source root")
    target = roots[0]["id"]
    if scan:
        require(target == origin["llbc_id"], "review found changed dispatcher target")
        method = root.rsplit(".", 1)[-1]
        raw = re.compile(rf"__\w+__{re.escape(method)}__invoke_raw")
        dispatchers = [f for f in functions if f["local"] and
                       (f["path"].endswith(f"::__{method}::invoke_raw")
                        or raw.fullmatch(f["path"].rsplit("::", 1)[-1]))]
        require(len(dispatchers) == 1 and [dispatchers[0]["path"]] == origin["dispatchers"]
                and target in dispatchers[0]["calls"],
                "review could not reproduce dispatcher call")
    pending, checked = [target], {}
    while pending:
        fid = pending.pop()
        if fid in checked:
            continue
        fn = by_id.get(fid)
        require(fn and fn["body_available"] and not fn["unresolved_calls"], "review found open dependency")
        require(fn["local"] or not origin.get("compatibility"), "dependency in compatibility extraction")
        beg, end = fn["span"]["beg"], fn["span"]["end"]
        require(beg and end, "review missing source location")
        span = fn["file"], beg["line"], beg["col"], end["line"], end["col"]
        candidates = entries.get(span, [])
        require(len(candidates) == 1, f"review found ambiguous or missing Lean declaration at {span}")
        name, digest = candidates[0]
        require(fid != target or name == root, "review found different Lean root")
        checked[fid] = dict(lean=name, rust=fn["path"], span=list(span), declaration_sha256=digest)
        pending.extend(fn["calls"])
    require(len({v["lean"] for v in checked.values()}) == len(checked), "duplicate reviewed Lean name")
    for fid, row in checked.items():
        row["calls"] = sorted(checked[c]["lean"] for c in by_id[fid]["calls"])
    return sorted(checked.values(), key=lambda row: row["lean"])


def review(lean, origin, root, selectors):
    """Keep receipts independent of temporary directories and Charon's local IDs."""
    report = dict(format="srbl-translation-review-v1", status="blocked", root=root,
                  selectors=selectors, scope="dispatcher, reachable static calls, spans and generated Lean definitions",
                  correspondence="open")
    path = lean / "translation-review.json"
    try:
        if origin.get("compatibility"):
            report["compatibility"] = {k: v for k, v in origin["compatibility"].items() if k != "path"}
        original = _snapshot(Path(origin["artifact"]), origin, root, scan=True)
        scoped = _snapshot(lean / "EndpointScan/Funs.lean", origin, root, scan=False)
        require(original == scoped, "workspace and isolated translations disagree")
        report.update(status="matched", declarations=scoped)
        diverging_calls.merge(report, lean / "contract.llbc")
    except (CheckError, KeyError, OSError, TypeError, ValueError) as error:
        report["diagnostic"] = str(error)
        write_json(path, report)
        raise CheckError(f"native translation review blocked: {error}") from error
    write_json(path, report)
    return report
