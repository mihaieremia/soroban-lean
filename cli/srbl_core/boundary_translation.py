"""Conditional endpoint translations with explicit, unproved call boundaries.

Keep wrappers inspectable when Aeneas cannot translate a reachable helper.
Never install these artifacts as native proof inputs or upgrade scan verdicts.
"""
from pathlib import Path
import re
import subprocess
import time

from .build_repair import _snapshot
from .evidence import fingerprint
from . import diverging_calls
from .execution import CheckError, digest, require, write_json
from .extraction import call_graph, link_sources, source_inventory
from .native_extract import _cargo_args
from .scan import scan_dispatchers, scan_dispatched_roots, scan_extract
from .translation_review import _declarations

_CODEC = "{impl soroban_env_common::convert::TryFromVal<_,_> for _}::try_from_val"
_PATH = re.compile(r"[a-zA-Z_]\w*(?:::[a-zA-Z_]\w*)+", re.ASCII)
_ERRORS = (CheckError, OSError, TypeError, KeyError, ValueError, subprocess.TimeoutExpired)


def _span(fn):
    beg, end = fn["span"]["beg"], fn["span"]["end"]
    require(fn["file"] and beg and end, "missing source location")
    return fn["file"], beg["line"], beg["col"], end["line"], end["col"]


def _identify(row, functions, by_id):
    """Match the exact dispatcher edge and direct calls despite LLBC renumbering."""
    name = row["name"]
    require(row["abi"]["name"] == name, "changed ABI method name")
    dispatchers = scan_dispatchers(name, functions)
    targets = scan_dispatched_roots(name, functions)
    require(len(dispatchers) == len(targets) == 1, "expected a unique native dispatcher and target")
    raw, target = dispatchers[0], targets[0]
    require(raw["body_available"] and _PATH.fullmatch(raw["path"]) and target["local"]
            and target["public"] and target["body_available"] and not target["unresolved_calls"],
            "missing local endpoint body or unresolved direct call")
    expected = [{k: target[k] for k in ("path", "file", "line", "local", "body_available")}]
    require(row["generated_roots"] == expected, "different initial dispatcher target")
    calls = [by_id[i] for i in target["calls"]]
    require(all(i["id"] != target["id"] for i in calls), "recursive endpoint")
    direct = sorted((i["local"], i["path"], _span(i)) for i in calls)
    require(len(direct) == len(set(direct)), "ambiguous direct calls")
    identity = dict(abi=row["abi"], dispatcher=raw["path"], dispatcher_span=_span(raw),
                    rust=target["path"], span=_span(target), direct=direct)
    return identity, target


def _verified(row, before, functions, by_id, declarations, compatibility):
    identity, target = _identify(row, functions, by_id)
    require(identity == before, "dispatcher, root span or direct calls changed")
    defs = declarations.get(identity["span"], [])
    require(len(defs) == 1, "missing or ambiguous wrapper definition")
    root, declaration = defs[0]
    require(target["lean_candidates"] == [root] and root.endswith("." + row["name"]),
            "Lean root does not match local endpoint")
    graph = call_graph(functions, [target])
    require(not graph["missing_function_ids"], "incomplete static call inventory")
    opaque = [by_id[i] for i in graph["body_unavailable"]]
    helpers = sorted({i["path"] for i in opaque if i["local"]})
    external = sorted({i["path"] for i in opaque if not i["local"]})
    assumptions = ["Conditional wrapper translation only. No theorem or host correspondence follows.",
                   "Opaque local helpers and external calls need independent specifications.",
                   "SDK TryFromVal conversion bodies may be opaque."]
    if compatibility:
        assumptions.append("Uses the extraction-only ethnum compatibility override.")
    if graph["unresolved_calls"]:
        assumptions.append("Indirect or trait calls in the reachable closure remain unresolved.")
    return dict(status="conditional", root=root, rust=target["path"], file=target["file"],
                span=target["span"], dispatcher=identity["dispatcher"], identity_sha256=fingerprint(identity),
                declaration_sha256=declaration, local_helpers=helpers, external_calls=external,
                unresolved_calls=graph["unresolved_calls"], assumptions=assumptions,
                proof="open", correspondence="open")


def _baseline(project):
    """Use only the original full Charon pass or its known ethnum retry."""
    require(not project["project"]["feature_flags"], "nondefault Cargo features")
    for attempt in project["attempts"]:
        if attempt.get("mode") != "native" or not attempt.get("stages"):
            continue
        flags = attempt.get("flags", {}).get("charon", [])
        if any(f in flags for f in ("--start-from", "--opaque", "--include")):
            continue
        stage = attempt["stages"][0]
        if stage["stage"] == "charon" and stage["status"] == "passed":
            path = Path(stage["log"]).parent / "contract.llbc"
            diverging_calls.recorded(path)
            return path, attempt
    raise CheckError("no original dispatcher inventory")


def _without_failures(entries, log):
    """Separate failing endpoints by source location, without editing generated code."""
    if not log.is_file():
        return []
    spans = re.findall(r"^Source: '([^']+)', lines (\d+):\d+-\d+:\d+", log.read_text(errors="replace"), re.M)
    return [(row, ident) for row, ident in entries if not any(
        file == ident["span"][0] and ident["span"][1] <= int(line) <= ident["span"][3]
        for file, line in spans)]


def recover_boundaries(workspace, package, project, rows, out, *, budget=60):
    """Try one package batch and at most two refinements under a shared command budget."""
    require(_PATH.fullmatch(package.replace("-", "_") + "::root"), "unexpected package name")
    baseline, attempt = _baseline(project)
    deadline = time.monotonic() + budget
    inputs, initial = _snapshot(workspace, out), digest(baseline)
    cargo = [*_cargo_args(package, attempt), "--offline"]
    original = source_inventory(baseline, scan_metadata=True)
    by_id = {fn["id"]: fn for fn in original}
    candidates, errors = [], {}
    for row in rows:
        try:
            identity, _ = _identify(row, original, by_id)
            if any(local and _PATH.fullmatch(path) for local, path, _ in identity["direct"]):
                candidates.append((row, identity))
        except _ERRORS as exc:
            errors[row["name"]] = str(exc)
    if not candidates:
        return
    out.mkdir(parents=True, exist_ok=False)
    report = dict(format="srbl-boundary-translations-v1", original_llbc_sha256=initial,
                  workspace_sha256=fingerprint(inputs), attempts=[], errors=errors,
                  translations={}, correspondence="open")
    pending = [candidates]
    for number in range(3):
        remaining = int((deadline - time.monotonic()) / 2)
        if not pending or remaining < 1:
            break
        batch = pending.pop(0)
        dispatchers = sorted(ident["dispatcher"] for _, ident in batch)
        paths = {path for _, ident in batch for local, path, _ in ident["direct"]
                 if local and _PATH.fullmatch(path)}
        # Charon source paths omit inherent impl components. Include the
        # corresponding matcher for such methods, then verify every root.
        opaque = paths | {p.rsplit("::", 1)[0] + "::_::" + p.rsplit("::", 1)[1] for p in paths}
        dest = out / f"batch-{number + 1}"
        result, _ = scan_extract("boundary", workspace, dest, remaining, cargo,
                                 start_from=dispatchers, opaque=sorted(opaque | {_CODEC}))
        report["attempts"].append(result)
        if result["status"] != "generated":
            if len(batch) > 1:
                rest = _without_failures(batch, dest / "aeneas.log")
                if 0 < len(rest) < len(batch):
                    pending.append(rest)
                else:
                    middle = len(batch) // 2
                    pending.extend((batch[:middle], batch[middle:]))
            continue
        lean = Path(result["lean"])
        scoped = link_sources(dest / "contract.llbc", lean, full_span=True)
        index = {fn["id"]: fn for fn in scoped}
        declarations = _declarations(lean)
        for row, identity in batch:
            try:
                entry = _verified(row, identity, scoped, index, declarations, attempt.get("compatibility"))
                entry = diverging_calls.merge(entry, dest / "contract.llbc")
                report["translations"][row["name"]] = dict(entry, batch=number + 1)
            except _ERRORS as exc:
                errors[row["name"]] = str(exc)
    require(inputs == _snapshot(workspace, out) and digest(baseline) == initial, "changed translation inputs")
    write_json(out / "report.json", report)
    for row in rows:
        if row["name"] in report["translations"]:
            row["boundary_translation"] = report["translations"][row["name"]]
