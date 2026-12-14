"""Orchestrate independent requirement drafts and replay checked source evidence."""
from argparse import Namespace
from collections import defaultdict
from pathlib import Path
import json
import os

from . import address_slot, automatic, diverging_calls, obligations, parallelism
from .demo import new_run, offline
from .evidence import fingerprint
from .execution import CheckError, digest, require, write_json
from .goals import PRIORITY, STATUS
from .lean import PROOF_FILE, theorem_commands
from .pipeline import ERRORS, read
from .routing import Router
from .source_replay import module_pins, module_sources
from .strategy_provenance import Knowledge, validate_directory
from .scan import scan_workspace

FORMAT = "srbl-hybrid-v1"


def _inputs(args, out):
    inputs = dict(sources=automatic.workspace_inputs(args.workspace, out),
                  lock=digest(args.workspace / "Cargo.lock"),
                  **{name: digest(path) if path else None for name, path in
                     (("design", args.design), ("spec", args.spec))})
    if getattr(args, "intent_note", None):
        inputs["intent_note"] = digest(args.intent_note)
    return inputs


def _rows(source):
    for package, project in source["packages"].items():
        for name, endpoint in project["endpoints"].items():
            for row in endpoint.get("properties", [endpoint]):
                if "property" in row:
                    yield package + "::" + name, row


def _translation_artifacts(out):
    """Pin original discovery evidence separately from regenerated proof inputs."""
    for pattern in ("scan/report.json", "scan/*/*/contract.llbc",
                    "scan/*/*/contract.charon.llbc", "scan/*/*/contract.rewrite.json",
                    "translation-repair/*/boundary/batch-*/contract.charon.llbc",
                    "translation-repair/*/boundary/batch-*/contract.rewrite.json",
                    "scan/*/*/rust-inventory.json", "scan/*/*/EndpointScan/**/*.lean",
                    "translation-repair/*/boundary/report.json",
                    "translation-repair/*/boundary/batch-*/contract.llbc",
                    "translation-repair/*/boundary/batch-*/rust-inventory.json",
                    "translation-repair/*/boundary/batch-*/EndpointScan/**/*.lean"):
        for path in sorted(out.glob(pattern)):
            require(path.resolve().is_relative_to(out.resolve()) and path.is_file(),
                    "invalid translation artifact")
            yield path


def _receipt(folder):
    report = read(folder / "hybrid.json")
    require(report.get("format") == FORMAT and report.get("sha256") ==
            fingerprint({k: v for k, v in report.items() if k != "sha256"}),
            "hybrid report changed")
    for rel, pin in report["artifacts"].items():
        path = (folder / rel).resolve()
        require(path.is_relative_to(folder) and digest(path) == pin, f"changed evidence {rel}")
    return report


class Orchestration(Knowledge):
    """Reuse a proof only as a candidate after elaborating the current goal."""

    def __init__(self, scan, args, router, previous):
        super().__init__(args)
        self.scan = scan
        self.attempts = args.attempts
        self.proof_router = router if args.auto_repair and args.mode != "offline" else None
        self.freeform = bool(getattr(args, "freeform_proofs", False))
        self.previous = previous
        self.cached = {}
        if previous:
            _receipt(previous)
            for _, row in _rows(read(previous / "source/source.json")):
                if row.get("candidate_key") and row.get("status") in (
                        "proved_under_assumptions", "checked_under_adapter"):
                    self.cached[row["candidate_key"]] = row

    def candidate(self, row, lean, statement, supplied):
        key = row["candidate_key"] = fingerprint(dict(
            statement=statement, supplied=supplied, root=row["root"],
            imports=row["imported_models"], lock=self.scan["lockfile"]["after_sha256"],
            model=module_pins(lean)))
        old = self.cached.get(key)
        if not old:
            return None
        path = (self.previous / "source" / old["directory"] / "lean" / PROOF_FILE).resolve()
        require(path.is_relative_to(self.previous) and digest(path) == old["proof_sha256"],
                "cached proof changed")
        text = path.read_text()
        audit = "\n" + theorem_commands([row["theorem"]], True) + "\n#assert_module_standard_axioms\n"
        require(text.endswith(audit), "missing proof audit")
        row["candidate_origin"] = "previous"
        return text[:-len(audit)]


def scan_timeout(args):
    from .repository import SCAN_TIMEOUT
    value = getattr(args, "scan_timeout", None) or SCAN_TIMEOUT
    require(value > 0, "scan timeout must be positive")
    return value


def _scan(args, out, router):
    def attempt(root, dest):
        return scan_workspace(Namespace(workspace=root, package=getattr(args, "repo_packages", []), adapter=[],
                                        endpoint=getattr(args, "endpoint", []),
                                        changed=getattr(args, "changed", False),
                                        no_cache=getattr(args, "no_cache", False),
                                        soroban_lean=args.soroban_lean, timeout=scan_timeout(args), out=dest,
                                        strict_preflight=getattr(args, "strict", False),
                                        lazy_aeneas=(getattr(args, "lazy_aeneas", False)
                                                     or getattr(args, "effects", "text") == "llbc")))
    workspace = args.workspace
    try:
        scan = attempt(args.workspace, out / "scan")
        workspace = Path(scan["workspace"])
        if scan["status"] == "completed":
            return scan
        problem = json.dumps({k: [p.get("error", p["status"]), p.get("blockers", [])] for k, p in scan["packages"].items()})
    except ERRORS as error:
        problem = str(error)
    require(args.auto_repair, problem)
    from .build_repair import recover
    result = recover(workspace, out / "build-repair", stage="build", diagnostics=problem,
                     retry=lambda root: attempt(root, root.parent / "scan"),
                     router=router if args.mode != "offline" else None, attempts=args.attempts)
    write_json(out / "build-repair.json", result)
    require(result["status"] == "recovered", "build recovery incomplete")
    return result["result"]


def _draft(args, scan, router, *, document=None, index=None):
    from .hybrid_review import propose, review
    workspace = Path(scan["workspace"])
    sources = {pkg: (workspace / p["project"]["source"]).read_text()
               for pkg, p in scan["packages"].items()}
    if document is None and args.spec:
        document = read(args.spec)
    report = obligations.collect(scan, spec=document,
                                 design=args.design.read_text() if args.design else None,
                                 sources=sources, extended=args.mode != "assisted", index=index)
    if args.mode != "offline" and any(item.get("discoverable") for item in report["obligations"]):
        from .discover_rules import discover
        report = discover(report, scan, sources, router, **(index or {}))
    reviews = {}
    for item in report["obligations"]:
        key = item["id"]
        if len(item["entrypoints"]) != 1 or item["source"] in ("abi", "inferred"):
            continue
        endpoint = item["entrypoints"][0]
        abi = item["abi"][endpoint]
        predicate = item["predicate"]
        if address_slot.candidate(item):
            continue
        ai = item.get("resolvable") and not predicate and args.mode != "offline"
        try:
            if ai:
                predicate = propose(item, abi, router)
                report = obligations.resolve(report, scan, key, predicate)
            if predicate and (ai or args.independent_judge):
                reviews[key] = review(item, abi, predicate, router)
        except ERRORS as error:
            reviews[key] = dict(status="open", issues=[str(error)])
    return report, reviews


def _verdict(item, attempts, review, source, judge_required):
    rows = [r for _, r in attempts]
    covered = {target for target, _ in attempts} == set(item["entrypoints"])
    positive = {"proved_under_assumptions", "checked_under_adapter"}
    status = "open"
    def checked(row):
        return bool(row.get("statement_sha256") and row.get("proof_sha256") and row.get("root") and
                    row.get("replay") == "passed" and
                    (row.get("adapter") or row.get("translation_review", {}).get("status") == "matched"))

    if rows and covered and item["status"] == "ready":
        if any(r["status"] == "refuted" and checked(r) and r.get("counterexample") for r in rows):
            status = "refuted"
        elif all(r["status"] in positive and checked(r) for r in rows):
            status = "proved"
    result = dict(item, status=status, proof=status, source_report="source/source.json", correspondence="open")
    if review:
        result["intent"] = review["status"]
    elif item["source"] == "inferred":
        result["intent"] = "inferred"
    elif item["locked"] and item["predicate"] and not judge_required and not item.get("resolution"):
        result["intent"] = "locked"
    else:
        result["intent"] = "open"
    if review:
        result["review"] = review
    result["dependencies_sha256"] = fingerprint(dict(
        sources=source["sources"], tools=source["tools"], lock=source["lock_sha256"],
        dependencies=source["dependencies_sha256"], keys=[r.get("candidate_key") for r in rows]))
    result["checks"] = []
    for endpoint, row in attempts:
        check = {k: row[k] for k in ("root", "theorem", "status", "statement_sha256", "proof_sha256",
                 "directory", "counterexample", "replay", "diagnostics", "candidate_origin", "knowledge",
                 "llbc_rewrite") if k in row}
        if row.get("statement_sha256"):
            frozen = obligations.freeze(item, statement_sha256=row["statement_sha256"], root=row["root"],
                                        assumptions=source["assumptions"] + row.get("goal", {}).get("assumptions", [])
                                        + row.get("adapter", {}).get("assumptions", [])
                                        + row.get("assumptions", []),
                                        dependencies={"inputs": result["dependencies_sha256"]})
            check["frozen_sha256"] = frozen["sha256"]
        check["scope"] = "adapter" if row.get("adapter") or row["status"] == "checked_under_adapter" else "source"
        result["checks"].append(dict(check, endpoint=endpoint))
    if len(rows) == 1:
        for field in ("statement_sha256", "proof_sha256", "replay"):
            result[field] = rows[0].get(field)
    elif rows and all(r.get("replay") == "passed" for r in rows):
        result["replay"] = "passed"
    return result


def _finish(out, args, inputs, plan, reviews, source, router, models=(), repository=None):
    by_id = defaultdict(list)
    artifacts = [out / name for name in ("source/source.json", "resolved.json", "plan.json", "reviews.json")]
    if router.path.is_file():
        artifacts.append(router.path)
    for target, row in _rows(source):
        by_id[row["property"]["id"]].append((target, row))
        if row.get("replay") == "passed":
            directory = out / "source" / row["directory"]
            artifacts.extend([directory / "Signatures.lean", directory / "lean" / PROOF_FILE,
                              directory / "replay" / PROOF_FILE, directory / "replay/proof.log"])
            llbc = directory / "lean" / "contract.llbc"
            if llbc.is_file():
                artifacts.extend([llbc, *diverging_calls.pins(llbc)])
            for project in ("lean", "replay"):
                artifacts.extend(module_sources(directory / project))
    results = [_verdict(item, by_id[item["id"]], reviews.get(item["id"]), source,
                        args.independent_judge) for item in plan["obligations"]]
    codes = {source["exit_code"]}
    if models or repository is not None:
        artifacts.extend(p for p in (out / "stateful").rglob("*") if p.suffix in (".lean", ".json", ".log"))
        results += [item for item, _ in models]
        codes.update(code for _, code in models)
        inventory = repository["inventory"] if repository is not None else plan["inventory"]
        covered = {target for r in results for target in r["entrypoints"]}
        uncovered = sorted(set(inventory) - covered)
        if args.require_coverage and uncovered:
            codes.add(3)
            source["diagnostics"].append("state and source scopes exclude endpoints")
        if models:
            source["coverage"].update(known_endpoints=len(inventory), excluded=uncovered,
                                      model_checks=len(models))
        for item, _ in models:
            source["assumptions"].extend(item["assumptions"])
    source["diagnostics"].extend(n for n in getattr(router, "notes", []) if n not in source["diagnostics"])
    if not results or any(r["intent"] == "open" or r["status"] == "open" or
                          (args.independent_judge and r["intent"] != "matched") for r in results):
        codes.add(3)
    if any(row.get("translation_review", {}).get("status") == "blocked" for _, row in _rows(source)):
        codes.add(3)
    if inputs != _inputs(args, out):
        codes.add(4)
    code = next(c for c in PRIORITY if c in codes)
    report = dict(format=FORMAT, mode=args.mode, inputs=inputs, spec_sha256=inputs["spec"],
                  config={k: str(v.resolve()) if v else None for k, v in
                          (("workspace", args.workspace), ("soroban_lean", args.soroban_lean),
                           ("spec", args.spec), ("design", args.design))} | (
                      {"intent_note": str(args.intent_note.resolve())} if getattr(args, "intent_note", None) else {}),
                  require_coverage=args.require_coverage, independent_judge=args.independent_judge,
                  scan_timeout=scan_timeout(args),
                  auto_repair=args.auto_repair, provider=router.summary(), obligations=results,
                  coverage=source["coverage"], assumptions=source["assumptions"],
                  diagnostics=source["diagnostics"], status=STATUS[code], exit_code=code,
                  artifacts={str(p.relative_to(out)): digest(p) for p in artifacts})
    if repository is not None:
        report["repository"] = repository
    scan_report = out / "scan/report.json"
    if scan_report.is_file():
        from .sdk_versions import annotate
        annotate(report, json.loads(scan_report.read_text()))
    if repository is not None:
        from .repository_report import accounting, render
        for path in _translation_artifacts(out):
            report["artifacts"][str(path.relative_to(out))] = digest(path)
        report["accounting"] = accounting(report)
        if getattr(args, "strict", False):
            from .correspondence import attach
            attach(report, out, args)
            if inputs != _inputs(args, out):
                report.update(exit_code=4, status=STATUS[4])
        for path in render(out, report):
            report["artifacts"][str(path.relative_to(out))] = digest(path)
    if repository is not None and not getattr(args, "out", None):
        report["directory"] = str(out)
    report["sha256"] = fingerprint(report)
    write_json(out / "hybrid.json", report)
    _markdown(out, report)
    return report


def _reserve_replay_setup(args, scan, router, index):
    """Reserve one replay_setup request per map draft that may need a native replay.

    Discovery runs first and would otherwise spend the whole request budget, leaving
    every refutation that depends on skipped guards unreplayed. The count is an upper
    bound from the deterministic drafts; when the budget cannot also cover one
    discovery request per endpoint, the run says so.
    """
    if index is None or args.mode == "offline" or router.provider == "offline":
        return
    from . import map_drafts, state_candidates
    drafts, _ = state_candidates.analyze(scan, index["resolved"], index["closures"])
    needed = sum(1 for _ in map_drafts.drafts_for(drafts, index["resolved"], index["closures"]))
    limit = router.limits["max_requests"]
    # One draft and at most one refinement per map draft.
    granted = router.reserve("replay_setup", min(2 * needed, limit // 2),
                             f"{needed} map drafts may need native replay, one refinement each")
    endpoints = sum(len(project["endpoints"]) for project in scan["packages"].values())
    if 2 * needed > granted or endpoints + granted > limit:
        router.notes.append(f"provider budget: {limit} requests cannot cover discovery of {endpoints} endpoints "
                            f"and {needed} replay setups; raise --max-requests to replay every refutation")


def _router(args, out, previous=None):
    journal = getattr(args, "replay_journal", None)
    if journal and not previous:
        # Replay a recorded provider journal offline: requests match by digest, so
        # the run is deterministic whatever order parallel workers ask in.
        require(args.mode == "offline" and args.provider == "offline",
                "--replay-journal replays offline: use --mode offline --provider offline")
        require(Path(journal).is_file(), "missing provider journal")
        import shutil
        (out / "queue").mkdir(parents=True, exist_ok=True)
        shutil.copyfile(journal, out / "queue/router.json")
        return Router(out / "queue")
    if previous:
        import shutil
        journal = previous / "queue/router.json"
        if journal.exists():
            (out / "queue").mkdir()
            shutil.copyfile(journal, out / "queue/router.json")
        return Router(out / "queue")
    require(args.mode != "offline" or args.provider == "offline", "offline mode forbids providers")
    require(args.provider != "offline" or args.mode == "offline", "select an explicit draft provider")
    root = args.synthetic_root
    authorization = None
    if getattr(args, "authorization", None):
        from . import provider_authorization
        authorization = provider_authorization.load(args, out)
    if args.provider in ("claude", "codex") and authorization is None:
        require(root and root.is_dir(), "supply an isolated --synthetic-root")
        root = root.resolve()
        require(not args.soroban_lean.resolve().is_relative_to(root) and
                all(path.resolve().is_relative_to(root) for path in
                    (args.workspace, args.spec, args.design, getattr(args, "intent_note", None)) if path),
                "inputs outside synthetic root")
        require(not any(p.is_symlink() for p in (args.workspace / "src").rglob("*")),
                "unexpected symlink in synthetic sources")

    def permit(stage, packet):
        # Never route raw build logs, filesystem paths or arbitrary repair prompts.
        if stage not in ("propose", "review", "proof", "build_repair", "discover", "intent", "replay_setup"):
            return False
        body = json.dumps(packet)
        return not any(str(path) in body for path in (Path.home(), args.soroban_lean.resolve(), root) if path is not None)

    return Router(out / "queue", provider=args.provider, responses=args.responses,
                  attempts=args.attempts, timeout=args.timeout, budget=args.budget,
                  max_requests=args.max_requests, max_usd=getattr(args, "provider_max_usd", None), synthetic_root=root, permit=permit,
                  skills=getattr(args, "skills", None) or "auto", force_skills=getattr(args, "skill", None) or (),
                  model=getattr(args, "provider_model", None), provider_config=getattr(args, "provider_config", None) or (),
                  **({"authorization": authorization} if authorization is not None else {}))


def _execute(args, out, replay_from=None):
    offline()
    router = _router(args, out, replay_from)
    inputs = _inputs(args, out)
    scan = _scan(args, out, router)
    if args.auto_repair:
        from .translation_recovery import recover_scan
        scan = recover_scan(scan, Path(scan["workspace"]), out / "translation-repair",
                            router if args.mode != "offline" else None, args.attempts)
    require(_inputs(args, out) == inputs, "inputs changed during inventory")
    from . import hybrid_models
    index = None
    if getattr(args, "repository", False) and getattr(args, "indexed", True):
        from .repository import index_sources
        index = index_sources(scan)
    shared = []

    def settler():
        """One settlement backend per run, so user and provider intents number their checks apart."""
        if not shared:
            from .intent_settlement import backend
            shared.append(backend(index, args.soroban_lean, out, scan))
        return shared[0]
    spec = read(args.spec) if args.spec else None
    if isinstance(spec, dict) and spec.get("kind") == "invariant" and spec.get("scope") == "contract":
        require(getattr(args, "repository", False), "use repo for contract invariants")
        require(not args.design, "contract invariants require a standalone specification")
        from .correspondence import contract_invariant
        document, targets = None, [dict(id=spec["name"], kind="invariant", specification=spec)]
    elif isinstance(spec, dict) and spec.get("format") == "srbl-map-intent-v1":
        require(index is not None, "use repo for declared map intents")
        require(not args.design, "map intents require a standalone specification")
        from .intent_settlement import declared
        document, targets = None, [dict(id=row["id"], kind="map_intent", specification=row)
                                   for row in declared(spec, scan)]
    else:
        document, targets = hybrid_models.split(spec, scan)
    if targets and not (document or args.design):
        plan, reviews = dict(obligations=[]), {}
    else:
        if targets and document is None:
            document = dict(format="srbl-spec-v1", infer=True)
        _reserve_replay_setup(args, scan, router, index)
        plan, reviews = _draft(args, scan, router, document=document, index=index)
    models = []
    if targets:
        ids = {item["id"] for item in plan["obligations"]}
        require(not ids.intersection(item["id"] for item in targets), "duplicate model and source requirement ID")
        plan["inventory"] = [pkg + "::" + ep["name"] for pkg, project in scan["packages"].items()
                             for ep in project["endpoints"]]
        for i, item in enumerate(targets):
            if item["kind"] == "invariant":
                models.append(contract_invariant(spec, scan, args.soroban_lean, out / "stateful" / str(i)))
            elif item["kind"] == "map_intent":
                from .intent_drafts import settle
                models.extend(settle([item["specification"]], settler()))
            else:
                models.append(hybrid_models.verify(item, scan, args.soroban_lean, out / "stateful" / str(i)))
    direct = [item for item in plan["obligations"] if address_slot.candidate(item)]
    if direct:
        require(not targets or not any(item["id"] in {m["id"] for m in targets} for item in direct),
                "duplicate address check")
        plan["inventory"] = sorted(plan["selected"] + plan["excluded"])
        for ordinal, item in enumerate(direct):
            model, code = address_slot.verify(item, scan, args, out / "stateful" / f"address-{ordinal}", router)
            models.append((model, code))
            if "review" in model:
                reviews[item["id"]] = model["review"]
    if getattr(args, "draft_intent", False):
        # Independent intent from the interface alone, attributed to the provider.
        require(index is not None and args.mode != "offline", "provider intent needs repo in assisted or hybrid mode")
        from . import intent_drafts
        note = args.intent_note.read_text() if getattr(args, "intent_note", None) else None
        rows = intent_drafts.draft(scan, router, intent_drafts.analyses_for(scan, index), design=note)
        models.extend(intent_drafts.settle(rows, settler()))
    repo = None
    if getattr(args, "repository", False):
        from .repository import collect
        repo = collect(scan, plan, models, args.soroban_lean, out, index=index,
                       router=router if args.mode != "offline" or router.summary()["requests"] else None,
                       effects=getattr(args, "effects", None) or "text")
        if getattr(args, "repo_packages", None):
            repo["packages"] = sorted(set(args.repo_packages))
            repo["excluded_packages"] = sorted(k for k, v in scan["members"].items() if v["status"] == "excluded")
    write_json(out / "plan.json", plan)
    write_json(out / "reviews.json", reviews)
    resolved = out / "resolved.json"
    source_plan = dict(plan, obligations=[r for r in plan["obligations"] if r not in direct])
    if not source_plan["obligations"]:
        write_json(resolved, dict(format=hybrid_models.FORMAT, stateful=targets + direct))
        source = dict(format="srbl-model-only-v1", packages={}, diagnostics=[], assumptions=[],
                      coverage={}, exit_code=0)
        (out / "source").mkdir()
        write_json(out / "source/source.json", source)
        return _finish(out, args, inputs, source_plan, reviews, source, router, models, repo)
    write_json(resolved, obligations.to_spec(source_plan))
    from .hybrid_session import current
    previous = getattr(args, "previous_attempt", None)
    if previous is None and args.previous:
        previous = current(args.previous)
    ctx = Orchestration(scan, args, router, previous)
    ctx.index = index
    config = Namespace(workspace=Path(scan["workspace"]), soroban_lean=args.soroban_lean,
                       spec=resolved, rules=None, design=None, expect=None, storage_manifest=[],
                       require_coverage=args.require_coverage and not models, jobs=args.jobs, out=out / "source")
    source = automatic.automatic(config, orchestration=ctx)
    return _finish(out, args, inputs, source_plan, reviews, source, router, models, repo)


def start(args):
    validate_directory(args)
    require(not (args.rules or args.storage_manifest or args.expect or args.stop_after),
            "orchestrated runs use --spec and/or --design and complete all stages")
    require(args.attempts <= 12, "maximum 12 attempts")
    require(args.mode != "offline" or not args.independent_judge,
            "independent intent review requires a recorded or live provider")
    args.workspace = args.workspace.resolve()
    from .hybrid_session import start as start_session
    return start_session(args)


def _comparison(report, folder=None):
    strict = report.get("strict")
    rows = report["obligations"]
    if folder and (strict or any("model_evidence" in row for row in rows)):
        import copy
        from .correspondence import replay_view
        rows = copy.deepcopy(rows)
        strict = replay_view(report, folder, rows)
    return {k: report[k] for k in ("inputs", "mode", "status", "exit_code", "coverage", "assumptions")} | {
        "repository": report.get("repository"), "strict": strict,
        "obligations": [{k: row.get(k) for k in ("id", "status", "intent", "sha256", "review",
                          "dependencies_sha256", "predicate", "replay", "receipt", "theorem_types", "model_evidence")} | {
            "checks": [{k: c.get(k) for k in ("endpoint", "root", "theorem", "status",
                         "statement_sha256", "proof_sha256", "frozen_sha256", "replay", "scope")}
                       for c in row["checks"]]} for row in rows]}


def replay(args):
    from .hybrid_session import current as current_dir
    base = current_dir(args.evidence)
    old = _receipt(base)
    config = Namespace(**{k: Path(v) if v else None for k, v in old["config"].items()},
                       strict="strict" in old,
                       indexed="endpoint_index" in old.get("repository", {}),
                       repository="repository" in old, repo_packages=old.get("repository", {}).get("packages", []),
                       draft_intent=any(r.get("source") == "provider_intent" for r in old["obligations"]),
                       mode=old["mode"], independent_judge=old["independent_judge"],
                       require_coverage=old["require_coverage"], auto_repair=old["auto_repair"],
                       jobs=args.jobs, previous=None, previous_attempt=base, timeout=600, attempts=old["provider"]["limits"]["attempts"],
                       scan_timeout=old.get("scan_timeout"))
    config.jobs = parallelism.proof_jobs(config)
    out = new_run(args.out)
    require(_inputs(config, out) == old["inputs"], "original inputs changed, use a fresh run")
    current = _execute(config, out, replay_from=base)
    matched = _comparison(current, out) == _comparison(old, base)
    status = "matched" if matched else "changed"
    result = dict(status=status, exit_code=current["exit_code"] if matched else 4,
                  directory=str(out), original=old["sha256"], current=current["sha256"],
                  verdict=current["status"], provider="offline")
    write_json(out / "comparison.json", result)
    return result


def _markdown(out, report):
    def cell(text):
        return " ".join(str(text).split()).replace("|", "&#124;")

    lines = ["# Verification results", "",
             f"Overall verdict **{report['status']}**", "",
             "| Requirement | Endpoint | Origin | Intent | Proof | Replay |",
             "|---|---|---|---|---|---|"]
    if "accounting" in report:
        lines[2] = (f"Requested requirements **{report['status']}** · "
                    f"[Accounting checks](repository.md) **{report['accounting']['status']}**")
    for row in report["obligations"]:
        fields = (row["id"], ", ".join(row["entrypoints"]), row["source"],
                  row["intent"], row["status"], row.get("replay") or "pending")
        lines.append("| " + " | ".join(map(cell, fields)) + " |")
    lines += ["", "## Assumptions and outstanding work", "",
              "Each checked statement concerns the extracted model. Production host and "
              "compiled execution correspondence remain open.", ""]
    lines += ["- " + cell(a) for a in report["assumptions"] + report["diagnostics"]]
    for row in report["obligations"]:
        issues = row["diagnostics"] + row.get("review", {}).get("issues", [])
        issues += [d for check in row["checks"] for d in check.get("diagnostics", [])]
        for issue in issues:
            lines.append(f"- **{cell(row['id'])}** {cell(issue)}")
    lines += ["", "[Detailed evidence](hybrid.json) · [Source checks](source/source.json)", ""]
    (out / "report.md").write_text("\n".join(lines))
