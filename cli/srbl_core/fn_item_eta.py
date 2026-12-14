"""Eta-expand a function item passed as a closure, in an extraction-only workspace copy.

Passing a function item where `impl FnMut(&A, &B) -> R` is expected (for
example `run_batch(&env, entries, true, ops::supply::apply)`) makes Charon
emit an `{impl FnMut<(&'_0 A, &'_1 B), R> for for<'a, 'b> f}` shim whose
signature the pinned Aeneas rejects: "Unimplemented: found an occurrence of a
lifetime constraint relating a higher-ranked lifetime to a free lifetime"
(llbc/TypesAnalysis.ml, line 990). The closure `|a, b| f(a, b)` calls the same
function with the same arguments and translates.

`plan` reads a failed attempt, locates each such argument by the LLBC span of
the call that instantiates the shim, and requires exactly one textual
occurrence of the function path inside that span. `materialize` copies the
workspace sources (no `target`, no VCS) and applies only those edits, after
checking each original file digest. The record beside the copy pins both
digests of every edited file; `recorded` verifies it, and every evidence row
from such an attempt states ASSUMPTION.
"""
import json
import os
from pathlib import Path
import re
import shutil

from .execution import CheckError, digest, require

ASSUMPTION = ("Extraction used a workspace copy in which a function item passed as a closure argument was "
              "eta-expanded (f becomes |a, b| f(a, b)); the call is semantically identical. The edit, its "
              "source span and both file digests are pinned.")
RECORD = "srbl-fn-item-eta.json"
_ERROR = "a higher-ranked lifetime to a free lifetime"
_FN_TRAITS = {"FnOnce", "FnMut", "Fn"}
_SKIP = {"target", ".git", ".srbl", ".lake", "node_modules"}


def failed_shims(attempt):
    """Source spans (file, l0, c0, l1, c1) of the shim signatures the attempt's Aeneas stage rejected.

    Aeneas reports the shim at its function item's span. With -abort-on-error
    the error and its Source line are the only record, so read those.
    """
    stages = attempt.get("stages", [])
    if not stages or stages[-1]["stage"] != "aeneas" or stages[-1]["status"] != "failed":
        return set()
    log = Path(stages[-1].get("log") or "")
    if not log.is_file():
        return set()
    text = re.sub(r"\x1b\[[0-?]*[ -/]*[@-~]", "", log.read_text(errors="replace"))
    spans = set()
    for match in re.finditer(re.escape(_ERROR) + r"\.?\s*\nSource: '([^']+)', lines (\d+):(\d+)-(\d+):(\d+)", text):
        spans.add((match[1], *map(int, match.groups()[1:])))
    return spans


def _idents(name):
    return [part["Ident"][0] for part in name if "Ident" in part]


def _span(meta):
    data = meta["span"].get("Untagged", {}).get("data", {}) if isinstance(meta.get("span"), dict) else {}
    beg, end = data.get("beg") or {}, data.get("end") or {}
    return data.get("file_id"), beg.get("line"), beg.get("col"), end.get("line"), end.get("col")


def _statements(o):
    if isinstance(o, dict):
        if "kind" in o and "span" in o and isinstance(o.get("id"), int):
            yield o
        for v in o.values():
            yield from _statements(v)
    elif isinstance(o, list):
        for v in o:
            yield from _statements(v)


def _shims(data):
    """Map shim trait-impl id to (function decl) for Fn* impls whose self is a local function item."""
    tr = data["translated"]
    traits = {t["def_id"]: _idents(t["item_meta"]["name"]) for t in tr["trait_decls"] if t}
    by_span = {}
    for fn in tr["fun_decls"]:
        if fn and fn["item_meta"].get("is_local") and isinstance(fn.get("body"), dict):
            by_span.setdefault(_span(fn["item_meta"]), []).append(fn)
    fn_impls = [impl for impl in tr["trait_impls"] if impl and
                (lambda t: t[:3] == ["core", "ops", "function"] and t[-1] in _FN_TRAITS)(
                    traits.get(impl["impl_trait"]["id"], []))]
    ids = {impl["def_id"] for impl in fn_impls}
    shims = {}
    for impl in fn_impls:
        # Closures and shims name their call/call_mut/call_once methods under a Fn*
        # impl. A function item passed as a closure is the only owner outside one.
        owners = [fn for fn in by_span.get(_span(impl["item_meta"]), [])
                  if not any(part.get("Impl", {}).get("Trait") in ids for part in fn["item_meta"]["name"])]
        if len(owners) == 1:
            shims[impl["def_id"]] = owners[0]
    return shims


def _resolve(span_value, dedup):
    if "Value" in span_value:
        dedup[span_value["Value"][0]] = span_value["Value"][1]
        return span_value["Value"][1]
    return dedup.get(span_value.get("Deduplicated"))


def plan(llbc, workspace, only):
    """Return the edits for the function items whose spans are in `only` (from failed_shims)."""
    data = json.loads(Path(llbc).read_text())
    tr = data["translated"]
    files = {f["id"]: f["name"].get("Local") for f in tr["files"] if f}
    def located(fn):
        file_id, *rest = _span(fn["item_meta"])
        return (files.get(file_id), *rest)
    shims = {k: v for k, v in _shims(data).items() if located(v) in only}
    if not shims:
        return []
    edits = {}
    spans = {}
    for fn in filter(None, tr["fun_decls"]):
        if not isinstance(fn.get("body"), dict) or "Structured" not in fn["body"]:
            continue
        for st in _statements(fn["body"]["Structured"]["body"]):
            span = _resolve(st["span"], spans) if isinstance(st.get("span"), dict) else None
            kind = st["kind"]
            if not isinstance(kind, dict) or "Call" not in kind or not span:
                continue
            text = json.dumps(kind["Call"]["call"])
            used = {int(i) for i in re.findall(r'"TraitImpl": \{"id": (\d+)', text)} & shims.keys()
            for shim in sorted(used):
                target = shims[shim]
                path = _idents(target["item_meta"]["name"])
                arity = len(target["signature"]["inputs"])
                data_span = span["data"]
                file = files.get(data_span["file_id"])
                require(file and not Path(file).is_absolute(), "shim call outside the workspace")
                key = (file, data_span["beg"]["line"], data_span["beg"]["col"],
                       data_span["end"]["line"], data_span["end"]["col"], tuple(path))
                edits[key] = dict(file=file, span=list(key[1:5]), function="::".join(path), arity=arity)
    result = []
    for edit in sorted(edits.values(), key=lambda e: (e["file"], e["span"])):
        result.append(_locate(Path(workspace), edit))
    return result


def _offsets(text):
    starts = [0]
    for i, ch in enumerate(text):
        if ch == "\n":
            starts.append(i + 1)
    return starts


def _locate(workspace, edit):
    """Find the single argument occurrence of the function path in the call span."""
    path = workspace / edit["file"]
    require(path.resolve(strict=True).is_relative_to(workspace.resolve()), "edit outside the workspace")
    text = path.read_text()
    starts = _offsets(text)
    l0, c0, l1, c1 = edit["span"]
    begin, end = starts[l0 - 1] + c0, starts[l1 - 1] + c1
    segment = text[begin:end]
    name = edit["function"].split("::")[-1]
    # A path ending in the function name, not a call, a definition or part of a longer name.
    pattern = re.compile(r"(?<![\w:])((?:[A-Za-z_]\w*::)*" + re.escape(name) + r")(?![\w:])(?!\s*[(!])")
    found = [m for m in pattern.finditer(segment)
             if not re.search(r"\bfn\s+$", segment[:m.start()])]
    require(len(found) == 1, f"expected one function-item argument {edit['function']} in "
                             f"{edit['file']}:{l0}, found {len(found)}")
    m = found[0]
    params = ", ".join(f"__srbl_eta{i}" for i in range(edit["arity"]))
    after = f"|{params}| {m.group(1)}({params})"
    return dict(edit, offset=begin + m.start(), before=m.group(1), after=after,
                original_sha256=digest(path))


def materialize(workspace, edits, dest):
    """Copy the workspace sources to dest and apply the edits. Return the verified record."""
    workspace, dest = Path(workspace).resolve(strict=True), Path(dest)
    require(edits and not dest.exists(), "need edits and a fresh copy directory")

    target = dest.resolve()

    def ignore(folder, names):
        # Never copy the destination into itself when it lies inside the workspace.
        return [n for n in names if n in _SKIP or os.path.islink(os.path.join(folder, n))
                or target.is_relative_to(Path(folder, n).resolve())]
    shutil.copytree(workspace, dest, ignore=ignore)
    by_file = {}
    for edit in edits:
        by_file.setdefault(edit["file"], []).append(edit)
    files = []
    for file, group in sorted(by_file.items()):
        target = dest / file
        require(digest(workspace / file) == group[0]["original_sha256"] == digest(target),
                f"changed source before eta expansion: {file}")
        text = target.read_text()
        for edit in sorted(group, key=lambda e: e["offset"], reverse=True):
            start = edit["offset"]
            require(text[start:start + len(edit["before"])] == edit["before"], f"moved function item in {file}")
            text = text[:start] + edit["after"] + text[start + len(edit["before"]):]
        target.write_text(text)
        files.append(dict(file=file, original_sha256=group[0]["original_sha256"], rewritten_sha256=digest(target)))
    record = dict(name="fn_item_eta", assumption=ASSUMPTION, workspace=str(workspace),
                  edits=[{k: e[k] for k in ("file", "span", "function", "arity", "before", "after", "offset",
                                            "original_sha256")} for e in edits],
                  files=files)
    (dest / RECORD).write_text(json.dumps(record, indent=1, sort_keys=True))
    return record


def rematerialize(workspace, source_rewrite, dest):
    """Rebuild the same copy from a recorded rewrite; the file digests must match the record."""
    record = materialize(workspace, source_rewrite["edits"], dest)
    require(record["files"] == source_rewrite["files"], "eta rewrite does not reproduce its record")
    return record


def recorded(copy):
    """Verify a materialized copy against its record and the original workspace; None if not a copy."""
    copy = Path(copy)
    path = copy / RECORD
    if not path.exists():
        return None
    try:
        record = json.loads(path.read_text())
    except ValueError as error:
        raise CheckError(f"unreadable eta record {path}: {error}") from error
    require(record.get("name") == "fn_item_eta" and record.get("assumption") == ASSUMPTION, "unexpected eta record")
    original = Path(record["workspace"])
    for row in record["files"]:
        require(digest(copy / row["file"]) == row["rewritten_sha256"]
                and digest(original / row["file"]) == row["original_sha256"],
                f"eta-expanded source differs from its record: {row['file']}")
    return record


def evidence(copy):
    record = recorded(copy)
    if record is None:
        return {}
    return dict(assumptions=[ASSUMPTION], source_rewrite={k: record[k] for k in ("name", "edits", "files")})


def merge(target, copy):
    extra = evidence(copy)
    if extra:
        assumptions = target.setdefault("assumptions", [])
        if ASSUMPTION not in assumptions:
            assumptions.append(ASSUMPTION)
        target["source_rewrite"] = extra["source_rewrite"]
    return target
