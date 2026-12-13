"""Fresh native source proofs for Cargo workspaces. Inference is never approval."""
from argparse import Namespace
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re

from . import agents, formula, judge, scalar
from .demo import new_run, offline
from .evidence import fingerprint, model_inputs
from .execution import CheckError, digest, doctor, require, run, write_json
from .extraction import call_graph, link_sources
from .goals import PRIORITY, STATUS
from .host import report as host_report
from .infer import infer
from .lean import PROOF_FILE, compare_statements, signature_hashes, theorem_commands
from .manifest import IDENT, load, project_path, shape, string
from .pipeline import ERRORS, check_bridge, read
from .project import cargo_metadata
from .scan import scan_extract, scan_workspace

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
    prop, goal, signature, proof = scalar.template(MODULE, root, ep, op, rule.get("source", "inferred from Rust"))
    return prop, goal, signature.replace("soroban_sdk_aeneas_shim.Env", ENV), proof.replace(
        "soroban_sdk_aeneas_shim.Env", ENV)


def native_origin(ep):
    origins = [e for e in ep["evidence"] if e["mode"] == "native" and e["origin"] == "crate"
               and len(e["lean"]) == 1 and len(e["dispatchers"]) == 1]
    require(len(origins) == 1, "need one native dispatcher and local method")
    origin = origins[0]
    root, = origin["lean"]
    require(IDENT.fullmatch(root) and root.endswith("." + ep["name"]), "unexpected root")
    return root, origin


def isolate(workspace, package, ep, lean):
    root, origin = native_origin(ep)
    attempt, _ = scan_extract("native", workspace, lean, 300, ["--locked", "--package", package, "--lib"],
                              start_from=root.replace(".", "::"))
    write_json(lean / "extraction.json", attempt)
    require(attempt["status"] == "generated", "native method extraction blocked, inspect extraction.json")
    module = lean / MODULE
    functions = link_sources(lean / "contract.llbc", module / "Funs.lean", full_span=True)
    matches = [f for f in functions if f["local"] and f["public"] and f["name"] == ep["name"]
               and f["path"] == origin["rust"] and f["file"] == origin["file"] and f["span"] == origin["span"]
               and f["lean_candidates"] == [root]]
    require(len(matches) == 1, "scoped definition does not uniquely match the dispatcher source span")
    graph = call_graph(functions, matches)
    write_json(lean / "closure.json", graph)
    require(not any(graph[k] for k in ("body_unavailable", "unresolved_calls", "missing_function_ids")),
            "unresolved dependencies in method closure")
    require(not (module / "FunsExternal_Template.lean").exists(), "external function bindings required")
    types = module / "TypesExternal_Template.lean"
    if types.exists():
        require(re.findall(r"^axiom (.*)$", types.read_text(), re.M) == [ENV + " : Type"],
                "unsupported external types")
        (module / "TypesExternal.lean").write_text(f"import Aeneas\nabbrev {ENV} := Unit\n")
    return root, origin


def repair(lean, folder, prop, signature):
    # The proof engine only needs a local project description. No Cargo commands use this file.
    manifest = folder / "search.json"
    write_json(manifest, dict(version=1, contract="Cargo.toml", audit="audit/Cargo.toml",
        lean="lean", proof="lean/" + PROOF_FILE, wasm="unused.wasm", module=MODULE,
        lean_modules=False, wasm_test="unused", assumptions=["Source model only"], properties=[prop]))
    result = agents.prove(Namespace(manifest=manifest, property=prop["id"], out=folder / "repair",
        inventory=lean / "rust-inventory.json", signatures=signature, auto=True, attempts=5,
        provider=None, candidate=[], template=None, frozen=None))
    require(result["status"] == "candidate_checked", "proof search exhausted, inspect repair/attempts.json")
    return Path(result["candidate"]).read_text()


def verify_method(workspace, package, ep, source, supplied, folder, library, row, features):
    from .source_replay import prepare, replay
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
    run(["lake", "build", MODULE], lean, folder / "build.log", timeout=600)
    expected = signature_hashes(path, [name], lean, folder)
    imports = model_inputs(folder / "signature-imports.log")
    require(imports and all(imports.values()), "missing imported model sources")
    row["imported_models"] = imports
    issues.extend(judge.challenge(signature, name, lean, folder, root,
                                  expected=expected[name], module=MODULE + ".Funs"))
    if issues:
        row["status"] = "specification_blocked"
        return 3
    write_json(folder / "types.json", expected)
    audit = "\n" + theorem_commands([name], True) + "\n#assert_module_standard_axioms\n"

    def check(text):
        (lean / PROOF_FILE).write_text(text + audit)
        log = folder / "proof.log"
        run(["lake", "env", "lean", PROOF_FILE], lean, log, timeout=120)
        compare_statements(log, [name], expected)

    try:
        if proof is None:
            raise CheckError("needs proof search")
        check(proof)
    except CheckError:
        if proof is not None:
            (folder / "proof.log").rename(folder / "initial.log")
        if supplied and "operation" in supplied:
            try:
                witness = scalar.counterexample(MODULE, {"computation": root}, goal, lean, folder, native=True)
            except CheckError:
                witness = None
            if witness:
                (lean / PROOF_FILE).write_bytes((folder / witness["proof"]).read_bytes())
                replay(lean, library, folder / "replay", witness["theorem"],
                       {witness["theorem"]: witness["negation_sha256"]})
                row.update(status="refuted", statement_sha256=expected[name], counterexample=witness,
                           proof_sha256=digest(lean / PROOF_FILE), replay="passed")
                return 1
        check(repair(lean, folder, prop, path))
    replay(lean, library, folder / "replay", name, expected)
    require(path.read_text() == signature, "signature changed during proof")
    row.update(status="checked_under_adapter" if collection else "proved_under_assumptions",
               statement_sha256=expected[name],
               proof_sha256=digest(lean / PROOF_FILE), replay="passed",
               model={p.name: digest(p) for p in sorted((lean / MODULE).glob("*.lean"))})
    return 0


def attempt_method(job):
    row = job[-2]
    try:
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
                     automatic=runs[0]["automatic"], replay="passed")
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
    if not endpoints or report["coverage"]["unknown_packages"] or any(r["status"] not in accepted for r in endpoints):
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
    lines = ["# Source verification", "", f"Result **{report['status']}**", "",
             "Business intent and production correspondence remain open.", "",
             "| Package | Method | Origin | Result | Evidence |", "|---|---|---|---|---|"]
    for package, project in report["packages"].items():
        if not project["endpoints"]:
            lines.append(f"| {package} | unknown | inventory | {project['inventory']} | [scan](scan/report.json) |")
        for ep, row in project["endpoints"].items():
            for item in row.get("properties", [row]):
                link = item.get("directory", f"stateful/{package}") + "/"
                if not (out / link).exists():
                    link = "scan/report.json"
                lines.append(f"| {package} | {ep} | {item.get('origin', 'adapter')} | "
                             f"{item['status']} | [files]({link}) |")
    lines.extend(["", "See [source.json](source.json) for exact claims, assumptions and diagnostics."])
    (out / "README.md").write_text("\n".join(lines) + "\n")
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


def automatic(args):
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
        rules = rules_from(args.rules)
        storage = storage_bindings(args.storage_manifest)
        report["sources"] = workspace_inputs(workspace, out)
        report["tools"] = doctor(library)
        require(all(t["ok"] for t in report["tools"].values()), "run srbl doctor in the primed checkout")
        report["dependencies_sha256"] = digest(library / "examples/fee-split/lean/lake-manifest.json")
        scan = scan_workspace(Namespace(workspace=workspace, package=[], adapter=[], soroban_lean=library,
                                        timeout=600, out=out / "scan"))
        root = Path(scan["workspace"])
        report.update(members=scan["members"], lock_sha256=scan["lockfile"]["before_sha256"])
        if scan["status"] != "completed":
            report["diagnostics"].append(scan["status"])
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
                    jobs.append((root, package, ep, source.read_text(), supplied, target, library, attempt, cfg["features"]))
        with ThreadPoolExecutor(max_workers=args.jobs) as pool:
            codes.update(pool.map(attempt_method, jobs))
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
