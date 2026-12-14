"""One exact retry, followed by bounded conditional wrapper translations.

Re-extract from a byte-checked copy, never by rewriting the original crate
or editing the LLBC. This supplies candidate scan evidence. The normal
native isolation and independent translation review still run before proof.
Conditional translations are separate diagnostics and are never proof inputs.
"""
from copy import deepcopy
from pathlib import Path
import re
import subprocess

from .build_repair import _closure, recover
from .boundary_translation import recover_boundaries
from .evidence import fingerprint
from . import diverging_calls
from .execution import CheckError, digest, require, write_json
from .extraction import call_graph, link_sources, source_inventory
from .native_extract import native_origin
from .scan import annotate_rewrite, scan_dispatchers, scan_dispatched_roots, scan_endpoint, scan_extract

_ERRORS = (CheckError, OSError, TypeError, KeyError, ValueError, subprocess.TimeoutExpired)


def _blocked(row, reason):
    row.setdefault("diagnostics", []).append(dict(mode="native", stage="translation_repair", reason=reason))
    row.setdefault("blockers", []).append(dict(kind="translation_repair", detail=reason,
                                               recovery="Review the original dispatcher and its call closure."))


def _identity(functions, row, linked=False):
    """Compare exact dispatcher span, target and direct-call closure across renumbered LLBC."""
    name = row["name"]
    require(name == row["abi"]["name"], "changed endpoint ABI name")
    dispatchers = scan_dispatchers(name, functions)
    targets = scan_dispatched_roots(name, functions)
    require(len(dispatchers) == len(targets) == 1, "need a unique dispatcher and target")
    raw, target = dispatchers[0], targets[0]
    require(raw["body_available"] and raw["file"] and all(raw["span"].values()) and
            re.fullmatch(r"[a-zA-Z_]\w*(?:::[a-zA-Z_]\w*)+", raw["path"]), "missing dispatcher identity")
    expected = [{k: target[k] for k in ("path", "file", "line", "local", "body_available")}]
    require(expected == row["generated_roots"], "dispatcher target differs from initial scan")
    # SDK-generated client methods can share a path with the implementation.
    # Disambiguate via the dispatcher edge before comparing reachable bodies.
    reachable = call_graph(functions, [target])["reachable_static_functions"]
    graph = _closure(reachable, target["path"], linked)
    return dict(selector=raw["path"], file=raw["file"], span=raw["span"], closure_sha256=fingerprint(graph))


def _inventory(project):
    require(not project["project"]["feature_flags"], "retry cannot reproduce custom Cargo features")
    attempt = next((a for a in project["attempts"] if a.get("mode") == "native"), None)
    require(attempt and attempt["status"] == "failed" and not attempt.get("compatibility"),
            "no failed unmodified native extraction")
    stages = attempt["stages"]
    require(stages and stages[0]["stage"] == "charon" and stages[0]["status"] == "passed"
            and stages[-1]["stage"] == "aeneas", "no original Charon dispatcher inventory")
    path = Path(stages[0]["log"]).parent / "contract.llbc"
    diverging_calls.recorded(path)
    return path, source_inventory(path, scan_metadata=True)


def _retry_package(workspace, package, project, rows, out, router):
    require(re.fullmatch(r"[a-zA-Z_0-9][a-zA-Z_0-9-]*", package), "unexpected package name")
    initial_path, original = _inventory(project)
    initial_digest = digest(initial_path)
    selected = {}
    for row in rows:
        try:
            selected[row["name"]] = _identity(original, row)
        except _ERRORS as exc:
            _blocked(row, str(exc))
    if not selected:
        return
    selectors = sorted(item["selector"] for item in selected.values())

    def retry(copy):
        folder = copy.parent / "dispatchers"
        result, _ = scan_extract("native", copy, folder, 300,
                                 ["--locked", "--offline", "--package", package, "--lib"],
                                 start_from=selectors)
        result["selectors"] = selectors
        result["original_llbc_sha256"] = initial_digest
        write_json(copy.parent / "translation.json", result)
        require(result["status"] == "generated", "dispatcher translation failed, inspect translation.json")
        return result

    outcome = recover(workspace, out, stage="translate", diagnostics="blocked dispatcher extraction",
                      retry=retry, attempts=1, router=router,
                      scope=selectors[0] if len(selectors) == 1 else None)
    require(outcome["status"] == "recovered", outcome["diagnostics"][-1])
    require(digest(initial_path) == initial_digest, "original LLBC changed during recovery")
    attempt = outcome["result"]
    artifact = Path(attempt["lean"])
    diverging_calls.recorded(artifact.parent.parent / "contract.llbc")
    functions = link_sources(artifact.parent.parent / "contract.llbc", artifact, full_span=True)
    project["attempts"].append(attempt)
    for row in rows:
        name = row["name"]
        if name not in selected:
            continue
        try:
            require(_identity(functions, row, True) == selected[name], "dispatcher or call closure changed")
            evidence, reason = scan_endpoint(name, functions, "native")
            require(evidence, reason)
            annotate_rewrite(evidence, attempt)
            candidate = dict(evidence, mode="native", artifact=str(artifact))
            native_origin(dict(name=name, evidence=[candidate]))
            row["evidence"].append(candidate)
            row.update(status="translated", original_blockers=row.get("blockers", []), blockers=[],
                       translation_recovery=dict(identity=selected[name], original_llbc_sha256=initial_digest,
                                                 review="required", correspondence="open"))
        except _ERRORS as exc:
            _blocked(row, str(exc))


def recover_scan(scan, workspace, out, router, attempts):
    """Keep native proof candidates distinct from explicitly opaque wrappers."""
    require(type(attempts) is int and attempts > 0, "positive translation attempt limit required")
    result = deepcopy(scan)
    if result["status"] != "completed":
        return result
    workspace, out = Path(workspace).resolve(), Path(out).resolve()
    for package, project in result["packages"].items():
        rows = [r for r in project["endpoints"] if r["status"] in ("adapter_required", "translated_with_shim")
                and not any(ev["mode"] == "native" for ev in r["evidence"])]
        if not rows:
            continue
        try:
            require(Path(result["workspace"]).resolve() == workspace, "different scanned workspace")
            lock = result["lockfile"]
            require(lock["before_sha256"] == lock["after_sha256"] == digest(workspace / "Cargo.lock"),
                    "lockfile changed since inventory")
            _retry_package(workspace, package, project, rows, out / package, router)
        except _ERRORS as exc:
            for row in rows:
                if row["status"] != "translated":
                    _blocked(row, str(exc))
        pending = [row for row in rows if row["status"] != "translated"
                   and row.get("codec_translation", {}).get("status") != "conditional"]
        if pending:
            try:
                require(Path(result["workspace"]).resolve() == workspace, "different scanned workspace")
                lock = result["lockfile"]
                require(lock["before_sha256"] == lock["after_sha256"] == digest(workspace / "Cargo.lock"),
                        "lockfile changed since inventory")
                recover_boundaries(workspace, package, project, pending, out / package / "boundary")
            except _ERRORS as exc:
                project["boundary_diagnostic"] = str(exc)
    counts = dict.fromkeys(result["counts"], 0)
    for project in result["packages"].values():
        for row in project["endpoints"]:
            counts[row["status"]] = counts.get(row["status"], 0) + 1
    result["counts"] = counts
    result["boundary_translations"] = sum(
        row.get("boundary_translation", {}).get("status") == "conditional"
        for project in result["packages"].values() for row in project["endpoints"])
    return result
