"""Fresh native source proofs for Cargo workspaces. Inference is never approval."""
from argparse import Namespace
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import subprocess

from . import agents, formula, judge, lean_env, scalar
from .demo import new_run, offline
from .evidence import fingerprint, model_inputs
from .execution import CheckError, digest, doctor, require, run, write_json
from .native_extract import isolate, native_origin
from .goals import PRIORITY, STATUS
from .host import report as host_report
from .infer import infer
from .lean import PROOF_FILE, compare_statements, signature_hashes, theorem_commands
from .manifest import load, project_path, shape, string
from .pipeline import ERRORS, check_bridge, read
from .project import cargo_metadata
from .scan import scan_workspace

MODULE = "EndpointScan"
ENV = "soroban_sdk.env.Env"


def rules_from(path):
    if not path:
        return {}
    doc = read(path)
    shape(doc, ("format", "packages"), "source rules")
    require(doc["format"] == "srbl-source-rules-v1" and isinstance(doc["packages"], dict),
            "expected srbl-source-rules-v1 packages")
    rules = {}
    for package, endpoints in doc["packages"].items():
        require(isinstance(endpoints, dict) and endpoints, "expected nonempty endpoint rules")
        for ep, rule in endpoints.items():
            choices = rule if isinstance(rule, list) else [rule]
            require(choices, "expected at least one source rule")
            for rule in choices:
                require(isinstance(rule, dict) and string(rule.get("source")), "attribute each rule with source")
                if "proposition" in rule:
                    shape(rule, ("source", "proposition"), "Lean rule")
                    require(string(rule["proposition"]) and "{root}" in rule["proposition"],
                            "supply a Lean proposition with {root}")
                else:
                    op = rule.get("operation")
                    require(op in ("min", "max", "add", "mul", "sub", "expr", "fee-floor", "fee-ceiling"),
                            "unsupported source rule")
                    extra = ["formula"] if op == "expr" else ["denominator"] if op.startswith("fee-") else []
                    shape(rule, ("source", "operation", *extra), "arithmetic rule")
                    if "denominator" in rule:
                        require(type(rule["denominator"]) is int, "expected integer scale")
            rules[package, ep] = choices
    return rules


def propose(source, abi, root, supplied):
    ep = abi["name"]
    if supplied and "proposition" in supplied:
        claim = supplied["proposition"].replace("{root}", root)
        name = "SourceRule.selected"
        prop = dict(id="selected", kind="rule", endpoints=[ep], theorem=name, statement=claim)
        signature = (f"import {MODULE}\nimport SorobanLean.ProofAudit\nopen Aeneas Aeneas.Std Result\n"
                     f"def {name} : Prop :=\n  {claim}\n")
        return prop, dict(source=supplied["source"], statement=claim), signature, None
    rule = supplied or infer(source, ep)
    if not rule:
        from .simple_rule import simple_rule
        from .capped_rule import capped_rule
        return capped_rule(source, abi, root) or simple_rule(source, abi, root)
    op = rule["operation"]
    require([a["type"] for a in abi["inputs"]] == ["u32", "u32"], "expected two u32 arguments")
    if op.startswith("fee-"):
        require(abi["outputs"] == [{"tuple": {"value_types": ["u32", "u32"]}}]
                and [a["name"] for a in abi["inputs"]] == ["amount", "rate"], "expected fee ABI")
        op += "-" + str(rule["denominator"])
    else:
        require(abi["outputs"] == ["u32"], "expected u32 output")
        op = formula.operation(op, rule.get("formula"), None)
    prop, goal, signature, proof = scalar.template(MODULE, root, ep, op, rule.get("source", "inferred from Rust"), native=True)
    return prop, goal, signature.replace("soroban_sdk_aeneas_shim.Env", ENV), proof.replace(
        "soroban_sdk_aeneas_shim.Env", ENV)


def repair(lean, folder, prop, signature, *, context=None):
    # The proof engine only needs a local project description. No Cargo commands use this file.
    manifest = folder / "search.json"
    write_json(manifest, dict(version=1, contract="Cargo.toml", audit="audit/Cargo.toml",
        lean="lean", proof="lean/" + PROOF_FILE, wasm="unused.wasm", module=MODULE,
        lean_modules=False, wasm_test="unused", assumptions=["Source model only"], properties=[prop]))
    result = agents.prove(Namespace(manifest=manifest, property=prop["id"], out=folder / "repair",
        inventory=lean / "rust-inventory.json", signatures=signature, auto=True, attempts=5,
        provider=None, candidate=[], template=None, frozen=None), context=context)
    require(result["status"] == "candidate_checked", "proof search exhausted, inspect repair/attempts.json")
    return Path(result["candidate"]).read_text()


def verify_method(workspace, package, ep, source, supplied, folder, library, row, features, *, orchestration=None):
    from .source_replay import module_pins, prepare, replay
    lean = folder / "lean"
    _, origin = native_origin(ep)
    callees = origin["opaque_callees"]
    supported = ("soroban_sdk::bytes::", "soroban_sdk::vec::", "soroban_sdk::map::")
    collection = bool(callees) and all(c.startswith(supported) for c in callees)
    if collection:
        require(not origin["missing_function_ids"] and not origin["unresolved_calls"],
                "incomplete native collection closure")
        from .collection_bridge import extract_collection
        from .collection_rules import collection_rule
        require(not features, "collection extraction does not reproduce active Cargo features")
        root, row["adapter"] = extract_collection(workspace, package, ep, origin, folder, library)
        if supplied:
            require("proposition" in supplied, "use a Lean rule for collection methods")
            candidate = propose(source, ep["abi"], root, supplied)
        else:
            candidate = collection_rule(source, ep["abi"], root)
    else:
        root, origin = isolate(workspace, package, ep, lean)
        row["translation_review"] = origin["translation_review"]
        if origin.get("llbc_rewrite"):
            # The proof subject is a rewritten LLBC: the verdict states it.
            row["llbc_rewrite"] = origin["llbc_rewrite"]
            row["assumptions"] = list(origin["assumptions"])
        candidate = propose(source, ep["abi"], root, supplied)
    row.update(root=root, file=origin["file"], span=origin["span"])
    if not candidate:
        row["status"] = "no_rule"
        row["diagnostics"].append("provide an independent rule with --rules")
        return 3
    prop, goal, signature, proof = candidate
    name = prop["theorem"]
    row.update(goal=goal, theorem=name, status="open")
    path = folder / "Signatures.lean"
    path.write_text(signature)
    issues = row["findings"] = judge.judge(signature, root, name=name)
    if issues:
        row["status"] = "specification_blocked"
        return 3
    if not collection:
        prepare(lean, library)
    # setup-file builds the signature's complete import graph, including
    # EndpointScan. The independent replay still builds from fresh sources.
    context = lean_env.resolve(lean)
    setup = folder / "signature-imports.log"
    try:
        expected = signature_hashes(path, [name], lean, folder, context=context)
    finally:
        if setup.is_file():
            with setup.open("rb") as src, (folder / "build.log").open("wb") as dest:
                dest.writelines(line for line in src if not line.startswith(b'{"'))
    imports = model_inputs(setup)
    require(imports and all(imports.values()), "missing imported model sources")
    row["imported_models"] = imports
    issues.extend(judge.challenge(signature, name, lean, folder, root,
                                  expected=expected[name], module=MODULE + ".Funs", context=context))
    if issues:
        row["status"] = "specification_blocked"
        return 3
    write_json(folder / "types.json", expected)
    audit = "\n" + theorem_commands([name], True) + "\n#assert_module_standard_axioms\n"

    frozen_model = module_pins(lean)

    def check_subject():
        require(path.read_text() == signature and module_pins(lean) == frozen_model and
                model_inputs(folder / "signature-imports.log") == imports,
                "signature or model changed during proof")

    def check(text):
        (lean / PROOF_FILE).write_text(text + audit)
        log = folder / "proof.log"
        lean_env.check(run, lean, [PROOF_FILE], log, 120, context)
        compare_statements(log, [name], expected)

    def refute(witness):
        (lean / PROOF_FILE).write_bytes((folder / witness["proof"]).read_bytes())
        replay(lean, library, folder / "replay", witness["theorem"],
               {witness["theorem"]: witness["negation_sha256"]})
        check_subject()
        row.update(status="refuted", statement_sha256=expected[name], counterexample=witness,
                   proof_sha256=digest(lean / PROOF_FILE), replay="passed")
        return 1

    if orchestration:
        cached = orchestration.candidate(row, lean, expected[name], supplied)
        if cached is not None:
            proof = cached
    try:
        if proof is None:
            raise CheckError("needs proof search")
        check(proof)
    except (CheckError, subprocess.TimeoutExpired):
        if proof is not None:
            (folder / "proof.log").rename(folder / "initial.log")
        if supplied and "operation" in supplied:
            try:
                witness = scalar.counterexample(MODULE, {"computation": root}, goal, lean, folder, native=True, context=context)
            except CheckError:
                witness = None
            if witness:
                return refute(witness)
        try:
            check(repair(lean, folder, prop, path, context=context))
        except (CheckError, subprocess.TimeoutExpired):
            if supplied and "typed" in supplied and not collection:
                from .typed_witness import counterexample
                witness = counterexample(supplied["typed"], ep["abi"], root, path, expected, lean, folder, context=context)
                if witness:
                    return refute(witness)
            if not orchestration or not orchestration.auto_repair:
                raise
            from .proof_repair import repair as repair_proof
            check_subject()
            strategies = orchestration.knowledge_candidates(row, lean, expected[name], supplied, path)
            row["proof_repair"] = repair_proof(lean, folder, prop, path, expected, root,
                                                orchestration.proof_router, check,
                                                attempts=orchestration.attempts, local=True,
                                                strategies=strategies,
                                                freeform=getattr(orchestration, "freeform", False))
    replay(lean, library, folder / "replay", name, expected)
    check_subject()
    if "proof_repair" in row:
        require(digest(lean / PROOF_FILE) == row["proof_repair"]["attempts"][-1]["candidate_sha256"],
                "repaired proof changed during replay")
    checked = dict(status="checked_under_adapter" if collection else "proved_under_assumptions",
                   assumptions=row.get("assumptions", []) + row.get("adapter", {}).get("assumptions", []),
                   statement_sha256=expected[name],
                   proof_sha256=digest(lean / PROOF_FILE), replay="passed",
                   model=frozen_model)
    if "proof_repair" in row and row["proof_repair"].get("winning_origin") != "freeform":
        # Keep the original result open if dependency or replay validation fails.
        # Free-form bodies are never published as reusable tactic strategies.
        orchestration.publish_knowledge(row | checked, lean, expected[name], supplied, path,
                                        row["proof_repair"]["winning_proposal"])
    row.update(checked)
    return 0


def attempt_method(job, orchestration=None):
    row = job[-2]
    try:
        if orchestration:
            return verify_method(*job, orchestration=orchestration)
        return verify_method(*job)
    except ERRORS as error:
        row["diagnostics"].append(str(error))
        return 3 if isinstance(error, CheckError) else 2


def storage_bindings(paths):
    bindings = {}
    for path in paths:
        home, manifest = load(path)
        cargo = project_path(home, manifest["contract"])
        require(cargo not in bindings, "duplicate storage project")
        bindings[cargo] = path.resolve()
    return bindings


def storage_package(out, scan, package, project, manifest, cargo, entry):
    # Reuse the same two independent rebuilds and exact subject checks as pipeline.
    bridge = out / "storage" / package / "bridge.json"
    bridge.parent.mkdir(parents=True)
    write_json(bridge, {"format": "srbl-storage-auto-v1"})
    paths = dict(manifest=manifest, bridge=bridge)
    abi = {ep["name"]: ep["abi"] for ep in project["endpoints"]}
    require(len(abi) == len(project["endpoints"]), "duplicate storage endpoint")
    entry.update(endpoints={name: dict(abi=detail, status="open") for name, detail in abi.items()},
                 inputs={k: digest(v) for k, v in paths.items()}, diagnostics=[],
                 wasm_sha256=project["wasm"]["sha256"])
    code = check_bridge(package, entry, paths, abi, cargo, scan["lockfile"]["after_sha256"], out)
    runs = entry.pop("stateful")
    if not code:
        entry.update(scope=runs[0]["scope"], assumptions=runs[0]["assumptions"],
                     automatic=runs[0]["automatic"], drafts=runs[0]["drafts"], replay="passed")
    return code


def summarize(out, report, codes, expected):
    endpoints = [r for p in report["packages"].values() for r in p["endpoints"].values()]
    properties = []
    for row in endpoints:
        if "properties" in row:
            states = {p["status"] for p in row["properties"]}
            row["status"] = next(s for s in ("refuted", "translation_blocked", "specification_blocked",
                                               "no_rule", "open", "checked_under_adapter", "proved_under_assumptions") if s in states)
            properties.extend(row["properties"])
        elif "origin" in row:
            properties.append(row)
    report["coverage"] = dict(known_endpoints=len(endpoints), verdicts=dict(Counter(r["status"] for r in endpoints)),
        source_attempts=dict(Counter(r["status"] for r in properties)),
        unknown_packages=sum(p["inventory"] != "discovered" for p in report["packages"].values()))
    accepted = {"proved_under_assumptions", "checked_under_adapter"}
    selected = [r for r in endpoints if r["status"] != "out_of_scope"]
    if not selected or report["coverage"]["unknown_packages"] or any(r["status"] not in accepted for r in selected):
        codes.add(3)
    code = next(c for c in PRIORITY if c in codes)
    if not code:
        pin = fingerprint({k: v for k, v in report.items() if k != "directory"})
        if expected and expected != pin:
            code = 4
            report["diagnostics"].append(f"receipt changed from {expected} to {pin}")
        else:
            report["sha256"] = pin
    report.update(exit_code=code, status=STATUS[code])
    write_json(out / "source.json", report)
    from .source_report import render
    render(out, report)
    return report


def workspace_inputs(workspace, out):
    """Pin workspace manifests and Rust sources before running build scripts."""
    root = workspace.resolve()
    data = cargo_metadata(root, root / "Cargo.toml")
    base = Path(data["workspace_root"])
    files = {base / "Cargo.toml"}
    for package in data["packages"]:
        if package["id"] not in data["workspace_members"]:
            continue
        file = Path(package["manifest_path"])
        files.add(file)
        for target in package["targets"]:
            files.add(Path(target["src_path"]))
        for parent, dirs, names in os.walk(file.parent / "src"):
            dirs[:] = [d for d in dirs if Path(parent) / d != out]
            files.update(Path(parent) / n for n in names if n.endswith(".rs"))
    return {os.path.relpath(f, base): digest(f) for f in sorted(files)}


def automatic(args, *, orchestration=None):
    offline()
    library = (args.soroban_lean or Path(os.environ.get("SRBL_HOME", "."))).resolve()
    workspace = args.workspace or Path.cwd()
    out = new_run(args.out)
    codes = {0}
    report = dict(format="srbl-source-v1", directory=str(out), packages={}, diagnostics=[],
        assumptions=["Trusted Rust workspace, local toolchain, Charon and Aeneas translation.",
                     "Pure methods use Unit for Env. Adapter results depend on the indicated models."],
        correspondence="open", intent="unconfirmed")
    try:
        require(args.expect is None or re.fullmatch("[0-9a-f]{64}", args.expect), "invalid receipt SHA-256")
        require((library / "SorobanLean/ProofAudit.lean").is_file(), "set --soroban-lean or SRBL_HOME")
        pins = {}
        if args.rules:
            pins[args.rules] = report["rules_sha256"] = digest(args.rules)
        spec = getattr(args, "spec", None)
        design = getattr(args, "design", None)
        if design:
            require(not (spec or args.rules or args.storage_manifest), "--design needs a separate source run")
            pins[design] = report["design_sha256"] = digest(design)
        if spec:
            require(not args.rules and not args.storage_manifest, "--spec cannot combine with --rules or --storage-manifest")
            pins[spec] = report["spec_sha256"] = digest(spec)
            document = read(spec)
        rules = rules_from(args.rules)
        storage = storage_bindings(args.storage_manifest)
        report["sources"] = workspace_inputs(workspace, out)
        report["tools"] = doctor(library)
        require(all(t["ok"] for t in report["tools"].values()), "run srbl doctor in the primed checkout")
        report["dependencies_sha256"] = digest(library / "examples/fee-split/lean/lake-manifest.json")
        if orchestration and getattr(orchestration, "knowledge", None):
            orchestration.runtime = {k: report[k] for k in ("tools", "dependencies_sha256", "assumptions")}
        scan_args = Namespace(workspace=workspace, package=[], adapter=[], soroban_lean=library,
                              timeout=600, out=out / "scan")
        scan = orchestration.scan if orchestration else scan_workspace(scan_args)
        root = Path(scan["workspace"])
        report.update(members=scan["members"], lock_sha256=scan["lockfile"]["before_sha256"])
        if scan["status"] != "completed":
            report["diagnostics"].append(scan["status"])
            codes.add(3)
        if design:
            from .design import infer as infer_design
            proposal = infer_design(design, out / "design", out / "scan/report.json")
            report["design"] = {k: proposal[k] for k in ("citations", "drafted", "open")}
            report["diagnostics"].extend(proposal["diagnostics"])
            codes.add(proposal["exit_code"])
            spec = out / "design/spec.json"
            pins[spec] = report["spec_sha256"] = proposal["spec_sha256"]
            document = read(spec)
        if spec:
            from .spec_input import compile_spec
            rules, report["spec"] = compile_spec(document, scan)
            if getattr(args, "require_coverage", False) and report["spec"]["excluded"]:
                report["diagnostics"].append("full coverage required but spec excludes endpoints")
                codes.add(3)
        jobs = []
        for package, project in scan["packages"].items():
            entry = report["packages"][package] = dict(inventory=project["status"], endpoints={},
                                                        blockers=project["blockers"])
            if not project["endpoints"]:
                codes.add(3)
                continue
            wasm = Path(project["wasm"]["path"])
            entry["host"] = host_report(wasm)
            require(entry["host"]["wasm_sha256"] == project["wasm"]["sha256"], "Wasm changed")
            cfg = project["project"]
            source = root / cfg["source"]
            cargo = root / cfg["contract"]
            pins[source] = entry["source_sha256"] = digest(source)
            pins[wasm] = project["wasm"]["sha256"]
            pins[cargo] = entry["manifest_sha256"] = digest(cargo)
            if cargo.resolve() in storage:
                manifest = storage.pop(cargo.resolve())
                codes.add(storage_package(out, scan, package, project, manifest, cargo, entry))
                continue
            for index, ep in enumerate(project["endpoints"]):
                name = ep["name"]
                require(name not in entry["endpoints"], "duplicate ABI method")
                folder = out / "proofs" / package / str(index)
                row = entry["endpoints"][name] = dict(abi=ep["abi"], status="translation_blocked",
                    directory=str(folder.relative_to(out)), diagnostics=[])
                if spec and (package, name) not in rules:
                    row["status"] = "out_of_scope"
                    continue
                choices = rules.pop((package, name), [None])
                if len(choices) > 1:
                    row["properties"] = []
                for number, supplied in enumerate(choices):
                    target, attempt = folder, row
                    if len(choices) > 1:
                        target = folder / str(number)
                        attempt = dict(status="translation_blocked", diagnostics=[],
                                       directory=str(target.relative_to(out)))
                        row["properties"].append(attempt)
                    attempt["origin"] = "supplied" if supplied else "inferred"
                    if orchestration and getattr(orchestration, "knowledge", None):
                        attempt["abi"] = ep["abi"]
                    if spec and supplied:
                        attempt["property"] = {k: supplied[k] for k in ("id", "kind", "description", "locked")
                                               if k in supplied}
                        if "invariant" in supplied:
                            attempt["invariant"] = supplied["invariant"]
                        if "unsupported" in supplied:
                            attempt["status"] = "no_rule"
                            attempt["diagnostics"].append(supplied["unsupported"])
                            codes.add(3)
                            continue
                    index_data = getattr(orchestration, "index", None)
                    if index_data is not None:
                        binding = index_data["resolved"][package + "::" + name]
                        text = binding.get("source", "") if binding["status"] == "resolved" else ""
                        if binding.get("guards"):
                            # The literal method omits its attribute guard. Its model
                            # correspondence is open, so no source proof may stand for it.
                            attempt["status"] = "specification_blocked"
                            attempt["diagnostics"].append(
                                "attribute guard " + ", ".join(
                                    f"#[{g['attribute']}] ({g['model']})" for g in binding["guards"])
                                + " has open correspondence; source proof not attempted")
                            codes.add(3)
                            continue
                    else:
                        text = source.read_text()
                    jobs.append((root, package, ep, text, supplied, target, library, attempt, cfg["features"]))
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            if orchestration:
                from functools import partial
                worker = partial(attempt_method, orchestration=orchestration)
            else:
                worker = attempt_method
            codes.update(pool.map(worker, jobs))
        if storage:
            report["diagnostics"].append(f"unmatched storage projects: {list(storage.values())}")
            codes.add(2)
        if rules:
            report["diagnostics"].append(f"unknown source rules: {sorted(rules)}")
            codes.add(2)
        if (workspace_inputs(workspace, out) != report["sources"] or
                any(digest(p) != pin for p, pin in pins.items()) or
                report["lock_sha256"] and digest(root / "Cargo.lock") != report["lock_sha256"]):
            report["diagnostics"].append("source, manifest or lock changed")
            codes.add(4)
    except ERRORS as error:
        report["diagnostics"].append(str(error))
        codes.add(2)
    return summarize(out, report, codes, args.expect)
