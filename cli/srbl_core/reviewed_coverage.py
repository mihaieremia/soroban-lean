"""Reconcile reviewed functional proofs against an independent Wasm inventory.

A replay receipt alone says nothing about the Rust method. Rebuild the source
and helper receipts, rerun the trusted candidate generator, and require the
same proof inputs. The primary counts use the strongest evidence. any_scope also retains overlaps.
"""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import shutil
import tempfile

from . import (automatic, discover_rules, extraction, helper_closure, hybrid,
               obligations, repository, source_resolution)
from . import diverging_calls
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


def _native(target, ep, endpoint, scan, bindings, *, premises=False):
    """Bind one native extraction. Only a conditional law, whose helper results
    are explicit premises, may rest on a partial helper graph."""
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
    require(premises or resolved or (graph["status"] == "complete" and not evidence["unresolved_calls"]),
            "unresolved helper call without a concrete binding")
    artifact = Path(evidence["artifact"]).resolve(strict=True)
    attempts = [a for a in project["attempts"] if a.get("lean") == str(artifact) and a["status"] == "generated"]
    require(len(attempts) == 1 and artifact.parent.parent.parent == Path(project["wasm"]["path"]).parent,
            "missing native extraction")
    pins = attempts[0]["artifacts"]
    require(bindings["funs_sha256"] == pins["EndpointScan/Funs.lean"] == digest(artifact) and
            bindings["llbc_sha256"] == pins["contract.llbc"] == digest(artifact.parent.parent / "contract.llbc"),
            "changed native extraction")
    diverging_calls.recorded(artifact.parent.parent / "contract.llbc")


def _attempt(attempt, folder, pin, root, *, generated=None, funs_pin=None):
    """Match the original LLBC to a specific local method, even inside a batch."""
    flags = attempt["flags"]["charon"]
    require(flags.count("--dest-file") == 1 and flags[-1] != "--dest-file", "ambiguous LLBC destination")
    llbc = Path(flags[flags.index("--dest-file") + 1])
    require(llbc.resolve(strict=True) == llbc and llbc.name == "contract.llbc" and llbc.parent.parent == folder and
            digest(llbc) == attempt["artifacts"]["contract.llbc"] == pin,
            "different conditional input LLBC")
    diverging_calls.recorded(llbc)
    if generated is None:
        functions = extraction.source_inventory(llbc, scan_metadata=True)
    else:
        lean = llbc.parent / "EndpointScan/Funs.lean"
        require(attempt["status"] == "generated" and attempt["lean"] == str(lean)
                and lean.resolve(strict=True) == lean
                and digest(lean) == attempt["artifacts"]["EndpointScan/Funs.lean"] == funs_pin,
                "changed conditional Lean extraction")
        functions = extraction.link_sources(llbc, lean, full_span=True)
    methods = [fn for fn in functions if all(fn[k] == root[k] for k in
               ("path", "file", "line", "local", "body_available"))]
    require(len(methods) == 1 and root["local"] and root["body_available"],
            "conditional extraction does not contain this method")
    if generated is not None:
        name = generated.get("lean", generated.get("root"))
        require(generated["status"] == "conditional" and generated["proof"] == "open" and
                generated["rust"] == root["path"] and generated["file"] == root["file"] and
                generated["span"] == methods[0]["span"] and methods[0]["lean_candidates"] == [name] and
                name.endswith("." + root["path"].split("::")[-1]), "changed conditional method span")


def _conditional(target, ep, endpoint, scan, bindings, run, artifacts):
    """Original attempts stay immutable. Derivative hashes must also regenerate."""
    package, name = target.split("::")
    project = scan["packages"][package]
    folder = run / "scan" / package
    boundary = run / "translation-repair" / package / "boundary"
    graph_root = endpoint["closure"]["root"]
    require(ep["generated_roots"] == [graph_root] and "funs_sha256" in bindings and "llbc_sha256" in bindings,
            "conditional proof needs a pinned endpoint, LLBC and Lean artifact")
    if endpoint.get("translation") == "translated":
        # A native call law: the unmodified extraction, no derivative artifact.
        require(not {"normalized_llbc_sha256", "recovered_llbc_sha256", "normalization_sha256",
                     "codec_llbc_sha256", "modules_sha256"}.intersection(bindings) and
                "boundary_translation" not in endpoint and "codec_translation" not in endpoint,
                "derivative extraction bound to a native conditional law")
        _native(target, ep, endpoint, scan, bindings, premises=True)
        return
    attempts = [(a, folder) for a in project["attempts"] if a.get("endpoint") == name]
    report = {}
    path = boundary / "report.json"
    rel = str(path.relative_to(run))
    if rel in artifacts:
        require(digest(path) == artifacts[rel], "changed boundary report")
        report = read(path)
        attempts.extend((a, boundary) for a in report["attempts"])

    def failed(pin, mode=None):
        rows = [(a, base) for a, base in attempts if a["status"] == "failed"
                and (mode is None or a["mode"] == mode) and a.get("artifacts", {}).get("contract.llbc") == pin]
        require(len(rows) == 1, "ambiguous or missing failed LLBC input")
        _attempt(*rows[0], pin, graph_root)

    if "normalized_llbc_sha256" in bindings:
        require("normalization_sha256" in bindings and "modules_sha256" in bindings and
                bindings["normalized_llbc_sha256"] != bindings["llbc_sha256"],
                "missing LLBC normalization receipt")
        failed(bindings["llbc_sha256"])
        return
    if "codec_translation" in endpoint:
        generated = endpoint["codec_translation"]
        rows = [a for a, base in attempts if base == folder and a["mode"] == "codec" and a["status"] == "generated"]
        require(ep.get("codec_translation") == generated and len(rows) == 1, "missing codec translation")
        attempt, = rows
    else:
        generated = endpoint.get("boundary_translation")
        require(generated and report.get("translations", {}).get(name) == generated,
                "missing helper boundary translation")
        batch = generated["batch"]
        require(type(batch) is int and 1 <= batch <= len(report["attempts"]), "unknown boundary batch")
        attempt = report["attempts"][batch - 1]
        folder = boundary
    _attempt(attempt, folder, bindings["llbc_sha256"], graph_root,
             generated=generated, funs_pin=bindings["funs_sha256"])
    if "codec_llbc_sha256" in bindings:
        require({"recovered_llbc_sha256", "recovered_funs_sha256", "normalization_sha256"} <= bindings.keys()
                and bindings["recovered_llbc_sha256"] != bindings["codec_llbc_sha256"],
                "unbound derivative helper translation")
        failed(bindings["codec_llbc_sha256"], "codec")


def _match(candidate, frozen, name, inputs, record, endpoint=None):
    if (candidate["name"] != name or candidate["proof"] != inputs["proofs"][name] or
            candidate["prelude"] != inputs["prelude"] or
            any(candidate[k] != frozen[k] for k in ("statement", "scope", "assumptions", "coverage"))):
        return False
    bindings = dict(candidate["bindings"])
    bindings.setdefault("prelude_sha256", sha256(inputs["prelude"].encode()).hexdigest())
    if "inputs_sha256" in frozen["bindings"]:
        bindings["inputs_sha256"] = fingerprint(inputs)
    if bindings != frozen["bindings"]:
        return False
    if frozen["scope"] != "model" and frozen["origin"] == "reviewed_hypothesis":
        from .reviewed_workflow import mapped
        return mapped(record, candidate, endpoint)
    return True


def _verify(receipt, ep, record, endpoint, scan, library, run, artifacts, extension_cache):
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
        require(not {"normalized_llbc_sha256", "recovered_llbc_sha256", "normalization_sha256",
                     "codec_llbc_sha256"}.intersection(frozen["bindings"]),
                "derivative extraction cannot receive native source credit")
        _native(target, ep, endpoint, scan, frozen["bindings"])
    elif scope == "conditional":
        _conditional(target, ep, endpoint, scan, frozen["bindings"], run, artifacts)
    def extensions():
        # Scoped to this check only. Always regenerate independently of the
        # proof stage, but share a target's translations across its claims.
        if target not in extension_cache:
            from . import reviewed_extensions
            extension_cache[target] = tuple(reviewed_extensions.candidates(scan, target, record, endpoint))
        return extension_cache[target]

    if scope == "model":
        require(frozen["origin"] == "reviewed_hypothesis", "model without reviewed hypothesis")
        candidates = reviewed_claims.models(record, endpoint)
    elif scope == "conditional":
        candidates = extensions()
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

    def matches(rows):
        return any(_match(c, frozen, name, inputs, record, endpoint) for c in rows)

    found = matches(candidates)
    if scope == "source" and not found:
        found = matches(extensions())
    require(found, "cannot regenerate exact functional projection")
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
    extension_cache = {}
    for receipt in receipts:
        target = receipt["frozen"]["target"]
        require(target in targets, "receipt outside the Wasm ABI")
        proof = _verify(receipt, targets[target], records[target], endpoints[target], scan,
                        report["config"]["soroban_lean"], run, report["artifacts"], extension_cache)
        key = proof["replay_sha256"], proof["name"]
        require(seen.setdefault(key, target) == target, "one theorem reused across endpoints")
        if proof not in proofs[target]:
            proofs[target].append(proof)
    rows = {t: _row(endpoints[t], records[t], proofs[t], diagnostics.get(t, [])) for t in sorted(targets)}
    counts = Counter(r["status"] for r in rows.values())
    reviewed = sum(any(p["scope"] == "source" and p["origin"] == "reviewed_hypothesis"
                       for p in r["proofs"]) for r in rows.values())
    scopes = [{p["scope"] for p in row["proofs"]} for row in rows.values()]
    any_scope = {scope: sum(scope in s for s in scopes) for scope in _STATES}
    any_scope.update(any=sum(bool(s) for s in scopes), overlap=sum(len(s) > 1 for s in scopes))
    result = dict(format="srbl-reviewed-coverage-v1", original_sha256=report["sha256"], plan_sha256=plan_pin,
                  total=len(rows), source_proved=counts["source_proved"], reviewed_source_proved=reviewed,
                  conditional_checked=counts["conditional_checked"], model_checked=counts["model_checked"],
                  open=counts["open"], any_scope=any_scope, endpoints=rows)
    return dict(result, sha256=fingerprint(result))
