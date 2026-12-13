"""Reconcile reviewed functional proofs against an independent Wasm inventory.

A replay receipt alone says nothing about the Rust method. Rebuild the source
and helper receipts, rerun the trusted candidate generator, and require the
same proof inputs. Endpoint counts are disjoint, strongest evidence first.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import shutil
import tempfile

from . import (automatic, discover_rules, extraction, helper_closure, hybrid,
               obligations, repository, source_resolution)
from .evidence import fingerprint
from .execution import digest, require
from .manifest import string_list
from .pipeline import read
from .routing import Router

_STATES = {"source": "source_proved", "conditional": "conditional_checked", "model": "model_checked"}


def _inventory(run, report, scan, expected_count):
    repo = report["repository"]
    workspace = Path(scan["workspace"]).resolve(strict=True)
    require(scan["status"] == "completed" and workspace == Path(report["config"]["workspace"])
            and digest(workspace / "Cargo.lock") == report["inputs"]["lock"] and
            automatic.workspace_inputs(workspace, run) == report["inputs"]["sources"],
            "workspace or scan changed")
    result = {}
    for package, project in scan["packages"].items():
        wasm = project["wasm"]
        path = Path(wasm["path"]).resolve(strict=True)
        require(project["status"] == "discovered" and path.parent == run / "scan" / package and
                digest(path) == wasm["sha256"], "missing or changed Wasm artifact")
        abi = extraction.inventory(path)
        require(abi == [e["abi"] for e in project["endpoints"]], "different Wasm ABI")
        for ep in project["endpoints"]:
            target = package + "::" + ep["name"]
            require(target not in result and ep["abi"]["name"] == ep["name"], "ambiguous Wasm endpoint")
            result[target] = ep
    require(result and sorted(result) == sorted(repo["inventory"]) == sorted(repo["endpoint_index"]) and
            (expected_count is None or expected_count == len(result)), "incomplete ABI inventory")
    return result


def _records(run, plan_path, scan, index, targets):
    original = read(run / "plan.json")
    plan = read(plan_path)
    obligations._check(original)
    obligations._check(plan)
    if original != plan:
        # Supplemental discovery can only fill gaps in the original plan.
        # Never touch the live trial queue while checking the saved responses.
        with tempfile.TemporaryDirectory() as queue:
            shutil.copyfile(plan_path.parent / "queue/router.json", Path(queue) / "router.json")
            actual = discover_rules.discover(original, scan, {}, Router(queue, provider="offline"), **index)
            require(actual == plan, "supplemental plan did not replay offline")
    records = {}
    require(sorted(plan["selected"]) == sorted(targets) and not plan["excluded"], "partial discovery plan")
    for record in plan["obligations"]:
        obligations._check(record)
        target, = record["entrypoints"]
        require(target in targets and target not in records and record["abi"] == {target: targets[target]["abi"]},
                "expected one discovery record per Wasm endpoint")
        records[target] = record
    require(records.keys() == targets.keys(), "missing discovery record")
    return records, plan["sha256"]


def _native(target, ep, endpoint, scan, bindings):
    package = target.split("::")[0]
    project = scan["packages"][package]
    native = [e for e in ep["evidence"] if e["mode"] == "native"]
    require(ep["status"] == endpoint["translation"] == "translated" and len(native) == 1,
            "source credit requires one native translation")
    evidence, = native
    graph = endpoint["closure"]
    root = graph["root"]
    require(ep["generated_roots"] == [root] and
            all(evidence[k] == root[k] for k in ("file", "line")) and evidence["rust"] == root["path"]
            and not evidence["missing_function_ids"], "different native method or incomplete call graph")
    # These three methods expose a single FnOnce dictionary application.
    # Require the binding generated from the actual dictionary and closure.
    resolved = (target in {"backstop::reward_zone", "backstop::drop", "pool::get_reserve_list"}
                and graph["status"] == "partial" and not graph["generated"]
                and graph["unresolved"] == [package + "::storage::get_persistent_default: 1 unresolved calls"]
                and evidence["unresolved_calls"] == 1 and "resolved_call_sha256" in bindings)
    require(resolved or (graph["status"] == "complete" and not evidence["unresolved_calls"]),
            "unresolved helper call without a concrete binding")
    artifact = Path(evidence["artifact"]).resolve(strict=True)
    attempts = [a for a in project["attempts"] if a.get("lean") == str(artifact) and a["status"] == "generated"]
    require(len(attempts) == 1 and artifact.parent.parent.parent == Path(project["wasm"]["path"]).parent,
            "missing native extraction")
    pins = attempts[0]["artifacts"]
    require(bindings["funs_sha256"] == pins["EndpointScan/Funs.lean"] == digest(artifact) and
            bindings["llbc_sha256"] == pins["contract.llbc"] == digest(artifact.parent.parent / "contract.llbc"),
            "changed native extraction")


def _match(candidate, frozen, name, inputs, record):
    if (frozen["scope"] != "model" and frozen["origin"] == "reviewed_hypothesis"):
        from .reviewed_workflow import mapped
        if not mapped(record, candidate):
            return False
    if (candidate["name"] != name or candidate["proof"] != inputs["proofs"][name] or
            candidate["prelude"] != inputs["prelude"] or
            any(candidate[k] != frozen[k] for k in ("statement", "scope", "assumptions", "coverage"))):
        return False
    bindings = dict(candidate["bindings"])
    bindings.setdefault("prelude_sha256", sha256(inputs["prelude"].encode()).hexdigest())
    if "inputs_sha256" in frozen["bindings"]:
        bindings["inputs_sha256"] = fingerprint(inputs)
    return bindings == frozen["bindings"]


def _verify(receipt, ep, record, endpoint, scan, library):
    from . import reviewed_claims, reviewed_replay
    frozen, check, name = receipt["frozen"], receipt["check"], receipt["name"]
    target, scope = frozen["target"], frozen["scope"]
    if frozen["origin"] == "reviewed_hypothesis":
        reviewed_claims.validate(frozen, record, endpoint)
    else:
        reviewed_claims.validate_source(frozen, endpoint, target)
    folder = Path(check["directory"]).resolve(strict=True)
    require(Path(receipt["directory"]).resolve(strict=True) == folder and
            check["status"] == check["replay"] == "passed", "proof missing clean Lean replay")
    require(read(folder.parent / "frozen.json") == frozen and read(folder.parent / "receipt.json") == receipt,
            "different frozen proposition or receipt")
    inputs = read(folder / "inputs.json")
    reviewed_replay.validate(check, expected_inputs_sha256=fingerprint(inputs))
    require(reviewed_replay.dependencies(library, inputs["prelude"]) == check["dependencies"],
            "changed Lean dependencies")
    require(inputs["statements"] == {name: frozen["statement"]} and
            check["statement_text_sha256"][name] == frozen["statement_sha256"] and
            sha256(inputs["prelude"].encode()).hexdigest() == frozen["bindings"]["prelude_sha256"],
            "different Lean statement or prelude")
    if scope == "source":
        _native(target, ep, endpoint, scan, frozen["bindings"])
    if scope == "model":
        require(frozen["origin"] == "reviewed_hypothesis", "model without reviewed hypothesis")
        candidates = reviewed_claims.models(record, endpoint)
    else:
        package = target.split("::")[0]
        if package in ("pool", "pool-factory", "backstop"):
            from . import blend_proofs
            candidates = blend_proofs.candidates(scan, target, record, endpoint)
        elif package in ("contracts", "factory"):
            from . import comet_proofs
            candidates = comet_proofs.candidates(scan, target, record, endpoint)
        else:
            candidates = ()
    require(any(_match(c, frozen, name, inputs, record) for c in candidates), "cannot regenerate exact functional projection")
    return dict(name=name, scope=scope, origin=frozen["origin"], coverage=frozen["coverage"],
                assumptions=frozen["assumptions"], frozen_sha256=frozen["sha256"],
                replay_sha256=check["sha256"], statement_sha256=frozen["statement_sha256"])


def _row(endpoint, record, proofs, diagnostics):
    review = record.get("ai_review", {}).get("status", "missing")
    status = next((state for scope, state in _STATES.items()
                   if any(p["scope"] == scope for p in proofs)), "open")
    reasons = list(diagnostics)
    if status != "source_proved":
        if review != "matched":
            reasons.append("No supported source hypothesis." if review == "missing" else "Source review remains open.")
        if endpoint["translation"] != "translated":
            if "codec_translation" in endpoint:
                reasons.append("SDK conversions remain opaque.")
            elif "boundary_translation" in endpoint:
                reasons.append("Direct helper calls remain opaque.")
            elif endpoint["translation"] == "translated_with_shim":
                reasons.append("Only a shim translation is available.")
            else:
                reasons.append("No native Lean translation.")
        reasons.extend(endpoint["closure"]["unresolved"])
        if not diagnostics and endpoint["translation"] == "translated":
            reasons.append("No replayed source theorem for this native translation.")
    return dict(status=status, review=review, translation=endpoint["translation"],
                proofs=proofs, reasons=list(dict.fromkeys(reasons)), correspondence="open")


def check(run, plan_path, receipts, *, expected_count=None, diagnostics=None):
    """Check all submitted receipts or fail. Never silently drop invalid proofs."""
    run = Path(run).resolve(strict=True)
    report = hybrid._receipt(run)
    require("scan/report.json" in report["artifacts"] and "plan.json" in report["artifacts"],
            "unpinned scan or discovery plan, replay the repository offline first")
    scan = read(run / "scan/report.json")
    targets = _inventory(run, report, scan, expected_count)
    fresh = repository.index_sources(scan)
    records, plan_pin = _records(run, Path(plan_path), scan, fresh, targets)
    endpoints = report["repository"]["endpoint_index"]
    diagnostics = {} if diagnostics is None else diagnostics
    require(diagnostics.keys() <= targets.keys() and all(map(string_list, diagnostics.values())),
            "invalid endpoint diagnostics")
    proofs = {t: [] for t in targets}
    for target, ep in targets.items():
        endpoint = endpoints[target]
        require(endpoint["abi_sha256"] == fingerprint(ep["abi"]) and
                endpoint["source"] == source_resolution.receipt(fresh["resolved"][target]) and
                endpoint["closure"] == helper_closure.receipt(fresh["closures"][target]),
                f"changed ABI, method or helper graph for {target}")
    seen = {}
    for receipt in receipts:
        target = receipt["frozen"]["target"]
        require(target in targets, "receipt outside the Wasm ABI")
        proof = _verify(receipt, targets[target], records[target], endpoints[target], scan,
                        report["config"]["soroban_lean"])
        key = proof["replay_sha256"], proof["name"]
        require(seen.setdefault(key, target) == target, "one theorem reused across endpoints")
        if proof not in proofs[target]:
            proofs[target].append(proof)
    rows = {t: _row(endpoints[t], records[t], proofs[t], diagnostics.get(t, [])) for t in sorted(targets)}
    counts = Counter(r["status"] for r in rows.values())
    reviewed = sum(any(p["scope"] == "source" and p["origin"] == "reviewed_hypothesis"
                       for p in r["proofs"]) for r in rows.values())
    result = dict(format="srbl-reviewed-coverage-v1", original_sha256=report["sha256"], plan_sha256=plan_pin,
                  total=len(rows), source_proved=counts["source_proved"], reviewed_source_proved=reviewed,
                  conditional_checked=counts["conditional_checked"], model_checked=counts["model_checked"],
                  open=counts["open"], endpoints=rows)
    return dict(result, sha256=fingerprint(result))
