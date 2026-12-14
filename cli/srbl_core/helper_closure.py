"""Citation-backed static local callees from a fresh Charon workspace scan.

The graph describes implementation dependencies only. Never count source
availability, generated macro sites or external declarations as Lean proofs.
"""
from collections import defaultdict
from hashlib import sha256
from pathlib import Path

from .evidence import fingerprint
from . import diverging_calls
from .execution import CheckError, digest, require
from .extraction import source_inventory
from .infer import _tokens, _Unsupported
from .scan import scan_dispatchers, scan_dispatched_roots


def receipt(row):
    """Retain locations, graph and content pins without exporting helper bodies."""
    return dict(row, helpers=[{k: v for k, v in h.items() if k != "source"} for h in row["helpers"]])


def _result(root=None, helpers=(), generated=(), unresolved=(), external=(), root_call_sites=()):
    status = "open" if root is None else "partial" if unresolved else "complete"
    row = dict(status=status, root=root, helpers=list(helpers), generated=list(generated),
               unresolved=sorted(set(unresolved)), external=sorted(set(external)),
               root_call_sites=list(root_call_sites))
    row["sha256"] = fingerprint(receipt(row))
    return row


def _inventory(project):
    """Use only the full native graph. Scoped retries can hide sibling functions."""
    candidates = []
    for attempt in project.get("attempts", []):
        if attempt.get("mode") != "native":
            continue
        flags = attempt.get("flags", {}).get("charon", [])
        if ("--start-from" in flags or "--dest-file" not in flags
                or not any(s["stage"] == "charon" and s["status"] == "passed" for s in attempt["stages"])):
            continue
        path = Path(flags[flags.index("--dest-file") + 1])
        require(path.name == "contract.llbc" and path.resolve().parent.parent ==
                Path(project["wasm"]["path"]).resolve().parent, "unexpected Charon output location")
        # `--include <crate>` translates a workspace-member dependency with bodies.
        included = {flags[i + 1] for i, f in enumerate(flags[:-1]) if f == "--include"}
        candidates.append((path, attempt.get("artifacts", {}).get("contract.llbc"), included))
    require(len(candidates) == 1, "missing or ambiguous full native Charon inventory")
    path, pin, included = candidates[0]
    before = digest(path)
    require(pin is None or pin == before, "changed native Charon inventory")
    # The inventory may come from a rewritten LLBC; only unreachable calls differ.
    diverging_calls.recorded(path)
    rows = source_inventory(path, scan_metadata=True)
    require(before == digest(path), "changed native Charon inventory")
    functions = {row["id"]: row for row in rows}
    require(len(functions) == len(rows), "duplicate Charon function identity")
    for row in rows:
        # Bodies of an included workspace crate are followed like local ones.
        row["included"] = (not row["local"] and row["body_available"]
                           and row["path"].split("::")[0] in included)
    return functions, pin is not None


def _source(workspace, fn, cache):
    """Charon spans use one-based lines and half-open, zero-based Rust columns."""
    file = fn["file"]
    require(isinstance(file, str) and file.endswith(".rs") and not Path(file).is_absolute(),
            "expected workspace-relative Rust location")
    path = (workspace / file).resolve(strict=True)
    require(path == workspace / file and path.is_relative_to(workspace), "noncanonical source location")
    if path not in cache:
        raw = path.read_bytes()
        # Rust line numbers increment on LF. Unicode separators are legal in
        # string literals and must not shift later function locations.
        text = raw.decode()
        parts = text.split("\n")
        lines = [part + "\n" for part in parts[:-1]] + parts[-1:]
        cache[path] = lines, sha256(raw).hexdigest()
    lines, file_pin = cache[path]
    beg, end = fn["span"]["beg"], fn["span"]["end"]
    first, last = beg["line"], end["line"]
    left, right = beg["col"], end["col"]
    require(1 <= first <= last <= len(lines) and 0 <= left < len(lines[first - 1])
            and 0 <= right <= len(lines[last - 1]), "invalid Rust span")
    parts = lines[first-1:last]
    parts[-1] = parts[-1][:right]
    parts[0] = parts[0][left:]
    text = "".join(parts)
    require(text, "empty Rust span")
    relative = path.relative_to(workspace).as_posix()
    pin = sha256(text.encode()).hexdigest()
    return dict(path=fn["path"], file=relative, span=fn["span"], line=first, end_line=last,
                citation=f"{relative}#L{first}-L{last} sha256={pin}", sha256=pin,
                source_sha256=file_pin, source=text)


def _definition(text, name):
    """Decline derive/contract macro invocation sites and incomplete definitions."""
    tokens = list(_tokens(text))
    if "fn" not in tokens or not tokens or tokens[-1] != "}":
        return False
    start = tokens.index("fn")
    if tokens[start+1:start+2] != [name] or any(t in ("!", "{", ";") for t in tokens[:start]):
        return False
    depth = 0
    for i, token in enumerate(tokens):
        if token == "{":
            depth += 1
        elif token == "}":
            depth -= 1
            if depth < 0 or (not depth and i != len(tokens)-1):
                return False
    return depth == 0


def _signature_span(workspace, fn, cache):
    """An included crate's item span may cover only `fn name(..) -> T`: extend it through the body.

    The body is the brace block that starts right after the signature in the
    same file; the result must still pass `_definition`.
    """
    row = _source(workspace, fn, cache)
    if _definition(row["source"], fn["name"]) or "{" in row["source"]:
        return row
    lines, _ = cache[(workspace / fn["file"]).resolve(strict=True)]
    end = fn["span"]["end"]
    rest = lines[end["line"] - 1][end["col"]:] + "".join(lines[end["line"]:])
    opening = rest.find("{")
    require(opening >= 0 and not rest[:opening].strip(), "signature span is not followed by a body")
    depth, close = 0, None
    for i in range(opening, len(rest)):
        depth += {"{": 1, "}": -1}.get(rest[i], 0)
        if depth == 0:
            close = i
            break
    require(close is not None, "unterminated body after signature span")
    consumed = rest[:close + 1]
    last = end["line"] + consumed.count("\n")
    col = len(consumed) - (consumed.rfind("\n") + 1) if "\n" in consumed else end["col"] + len(consumed)
    extended = dict(fn, span=dict(beg=fn["span"]["beg"], end=dict(line=last, col=col)))
    return _source(workspace, extended, cache)


def _citable(workspace, fn, cache):
    """Whether a function's (possibly body-extended) span is a real, single definition."""
    try:
        row = _signature_span(workspace, fn, cache) if fn.get("included") else _source(workspace, fn, cache)
    except (CheckError, OSError, ValueError, _Unsupported):
        return False
    return _definition(row["source"], fn["name"])


def _endpoint(workspace, ep, functions, pinned, cache):
    rows = list(functions.values())
    dispatchers = scan_dispatchers(ep["name"], rows)
    roots = scan_dispatched_roots(ep["name"], rows)
    if len(dispatchers) != 1 or len(roots) != 1 or not roots[0]["local"]:
        return _result(unresolved=["missing or ambiguous local dispatcher target"])
    root, = roots
    expected = [{k: root[k] for k in ("path", "file", "line", "local", "body_available")}]
    if ep.get("generated_roots") != expected:
        return _result(unresolved=["dispatcher root differs from scan"])
    pending, visited, callers = [root["id"]], set(), defaultdict(set)
    external, unresolved = set(), set()
    if not pinned:
        unresolved.add("historical scan lacks Charon artifact digest")
    while pending:
        ident = pending.pop()
        if ident in visited:
            continue
        visited.add(ident)
        fn = functions.get(ident)
        if fn is None:
            unresolved.add("missing static call target")
        elif not fn["local"] and not fn.get("included"):
            external.add(fn["path"])
        elif fn.get("included") and (fn["unresolved_calls"] or not _citable(workspace, fn, cache)):
            # An included library function that cannot be followed or cited stays what it was
            # without --include: an external call, never a closure gap.
            external.add(fn["path"])
        elif not fn["body_available"]:
            unresolved.add(f"{fn['path']}: opaque local body")
        else:
            if fn["unresolved_calls"]:
                unresolved.add(f"{fn['path']}: {fn['unresolved_calls']} unresolved calls")
            # Referenced fn items are reached as if called (e.g. a batch leg). Closures are
            # followed only from the root, where a batch leg closure is written.
            children = fn["calls"] + fn.get("refs", []) + (fn.get("closures", []) if ident == root["id"] else [])
            for child in children:
                callers[child].add(fn["path"])
                pending.append(child)
    helpers, generated = [], []
    for ident in sorted(visited.intersection(functions)):
        fn = functions[ident]
        if not (fn["local"] or fn.get("included")) or not fn["body_available"] or fn["path"] in external:
            continue
        try:
            row = _signature_span(workspace, fn, cache) if fn.get("included") else _source(workspace, fn, cache)
            row["called_by"] = sorted(callers[ident])
            # Per-site callees, so a source call is typed by its exact LLBC target.
            row["call_sites"] = fn.get("call_sites", [])
            if fn.get("qualified"):
                row["qualified"] = fn["qualified"]
            if not _definition(row["source"], fn["name"]):
                generated.append({k: v for k, v in row.items() if k != "source"})
                unresolved.add(f"{row['path']}: generated or unsupported declaration at {row['citation']}")
            elif ident != root["id"]:
                helpers.append(row)
        except (CheckError, KeyError, TypeError, OSError, ValueError, _Unsupported):
            unresolved.add(f"{fn['path']}: unavailable Rust span")
    def key(row):
        return row["file"], row["line"], row["span"]["beg"]["col"], row["path"]

    return _result(expected[0], sorted(helpers, key=key), sorted(generated, key=key), unresolved, external,
                   functions[root["id"]].get("call_sites", []))


def inventory(scan, package):
    """Resolve all endpoints of one Cargo package, reading its native LLBC once."""
    project = scan["packages"][package]
    try:
        workspace = Path(scan["workspace"]).resolve(strict=True)
        functions, pinned = _inventory(project)
    except (CheckError, OSError, ValueError, KeyError, TypeError, IndexError, AttributeError) as error:
        issue = str(error) if isinstance(error, CheckError) else "unavailable native Charon inventory"
        return {ep["name"]: _result(unresolved=[issue]) for ep in project["endpoints"]}
    cache = {}
    return {ep["name"]: _endpoint(workspace, ep, functions, pinned, cache) for ep in project["endpoints"]}


def resolve(scan):
    """Map ABI targets to local source closures. External calls stay at the boundary."""
    return {package + "::" + name: row for package in scan["packages"]
            for name, row in inventory(scan, package).items()}
