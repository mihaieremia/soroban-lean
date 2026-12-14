"""Bind a conditional storage proof to a freshly inventoried Cargo package."""
from argparse import Namespace
import json
from pathlib import Path

from . import effect_records, slot_invariants, storage_effects, storage_invariants
from . import diverging_calls
from .automatic import workspace_inputs
from .demo import new_run, offline
from .evidence import fingerprint
from .execution import digest, require, write_json
from .native_extract import native_origin
from .pipeline import ERRORS, read
from .scan import scan_workspace

ARITHMETIC = {"init": [], "credit": ["Add", "Add"], "debit": ["Sub", "Sub"],
              "transfer": ["Sub", "Add"]}


def _operators(node):
    if isinstance(node, dict):
        if "BinaryOp" in node:
            yield node["BinaryOp"][0]
        for value in node.values():
            yield from _operators(value)
    elif isinstance(node, list):
        for value in node:
            yield from _operators(value)


def _binding(ep, method, role, source, root, fields, *, slots=False):
    name = ep["name"]
    inputs = [(k, "address" if v == "Address" else v) for k, v in method["inputs"].items()]
    abi = ep["abi"]
    require(abi["name"] == name and storage_effects.matches_output(method, abi["outputs"]) and
            [(a["name"], a["type"]) for a in abi["inputs"]] == inputs,
            f"{name}: storage method and Wasm interface disagree")
    lean, origin = native_origin(ep)
    require(not origin["unresolved_calls"] and not origin["missing_function_ids"] and
            (root / origin["file"]).resolve() == source.resolve(),
            f"{name}: unresolved source binding")
    artifact = Path(origin["artifact"])
    llbc = artifact.parent.parent / "contract.llbc"
    diverging_calls.recorded(llbc)
    decls = json.loads(llbc.read_bytes())["translated"]["fun_decls"]
    functions = [f for f in decls if f and f["def_id"] == origin["llbc_id"]]
    require(len(functions) == 1 and functions[0]["body"], f"{name}: missing native body")
    ops = list(_operators(functions[0]["body"]))
    if role == "update" or (slots and role == "init"):
        expressions = [effect_records.value_of(item) or "" for item in effect_records.of(method)]
        expressions.extend(method.get("result_expressions", []))
        expected = ["Add" if char == "+" else "Sub" for expr in expressions for char in expr if char in "+-"]
    else:
        expected = ARITHMETIC[role]
    require(ops == [{op: "Panic"} for op in expected],
            f"{name}: expected the checked arithmetic of {role}")
    from .storage_review import review
    checked = review(llbc, origin, method, fields)
    if slots:
        from . import slot_operands
        checked["operands"] = slot_operands.review(llbc, origin, method, fields)
    return dict(review=checked, abi=abi, rust=origin["rust"], lean=lean, span=origin["span"], role=role,
                dispatchers=origin["dispatchers"], opaque_callees=origin["opaque_callees"],
                arithmetic=ops, generated_sha256=digest(artifact))


def verify(args, *, inventory=None):
    offline()
    out = new_run(args.out)
    library = args.soroban_lean.resolve()
    result = dict(format="srbl-storage-workflow-v1", directory=str(out), status="blocked", exit_code=3,
                  correspondence="open", diagnostics=[], scope="accounting transition model")
    try:
        pins = {args.spec: digest(args.spec)}
        result["spec_sha256"] = pins[args.spec]
        doc = read(args.spec)
        result["sources"] = workspace_inputs(args.workspace, out)
        if inventory is None:
            scan = scan_workspace(Namespace(workspace=args.workspace, package=[args.package] if args.package else [],
                                            adapter=[], soroban_lean=library, timeout=600, out=out / "scan"))
        else:
            require(Path(inventory["workspace"]).resolve() == args.workspace.resolve(), "different workspace")
            scan = dict(inventory, packages={args.package: inventory["packages"][args.package]})
        require(scan["status"] == "completed" and len(scan["packages"]) == 1,
                "need one discovered contract, use --package for a workspace")
        package, project = next(iter(scan["packages"].items()))
        root = Path(scan["workspace"])
        from .source_resolution import resolve
        methods = resolve(scan)
        require(methods and all(m["status"] == "resolved" for m in methods.values()),
                "missing or ambiguous storage method")
        locations = {}
        for target, method in methods.items():
            source = root / method["file"]
            pins[source] = method["source_sha256"]
            locations[target.split("::")[1]] = source
        wasm = Path(project["wasm"]["path"])
        pins[root / "Cargo.lock"] = scan["lockfile"]["before_sha256"]
        pins[wasm] = project["wasm"]["sha256"]
        result.update(package=package, lock_sha256=pins[root / "Cargo.lock"], wasm_sha256=pins[wasm])
        effects = storage_effects.extract("\n".join(m["source"].lstrip() for m in methods.values()), list(locations))
        write_json(out / "effects.json", effects)
        require(not effects["diagnostics"], " | ".join(effects["diagnostics"]))
        require(isinstance(doc, dict), "expected a storage specification")
        slots = doc.get("format") == slot_invariants.FORMAT
        compiler = slot_invariants if slots else storage_invariants
        compiler.check_effects(doc, effects)
        roles = {k: "init" for k in doc["initializers"]}
        if slots:
            result["scope"] = "typed slot transition model"
            roles.update({name: "update" for name in doc["transitions"]})
        else:
            roles.update(doc["transitions"])
        result["bindings"] = {
            ep["name"]: _binding(ep, effects["endpoints"][ep["name"]], roles[ep["name"]],
                                 locations[ep["name"]], root, effects["fields"], slots=slots)
            for ep in project["endpoints"]}
        receipts = []
        for attempt in ("proof", "replay"):
            proof = compiler.verify(args.spec, out / attempt, effects, library)
            require(proof["exit_code"] in (0, 1), " | ".join(proof["diagnostics"]))
            receipts.append(proof["sha256"])
        require(receipts[0] == receipts[1], "model replay changed")
        require(workspace_inputs(args.workspace, out) == result["sources"] and
                all(digest(path) == pin for path, pin in pins.items()), "source or inputs changed")
        if proof["exit_code"] == 1:
            result["counterexample"] = proof["counterexample"]
        result.update(status=proof["status"], exit_code=proof["exit_code"], replay="passed",
                      model_receipt=receipts[0], assumptions=proof["assumptions"],
                      theorem_types=proof["theorem_types"], predicate=proof["predicate"])
        for key in ("returns", "postconditions", "successful_calls", "history_accounting"):
            if key in proof:
                result[key] = proof[key]
        result["sha256"] = fingerprint({k: v for k, v in result.items() if k != "directory"})
    except ERRORS as error:
        result["diagnostics"].append(str(error))
    write_json(out / "report.json", result)
    return result
