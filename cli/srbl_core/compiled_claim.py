"""Transfer one replayed repository arithmetic claim to its exact Wasm export."""
import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from dataclasses import dataclass
import itertools
import operator
import os
import re
import subprocess
import sys
from pathlib import Path

from . import formula, hybrid, repository_report, source_replay, typed_rule
from .execution import CheckError, digest, require, run, write_json
from .lean import statement_hashes
from .pipeline import read

ROOT = Path(__file__).resolve().parents[2]
HERE = ROOT / "experiments/wasm/translation"
VALUES = (0, 1, 2, 2**16 - 1, 2**31 - 1, 2**31, 2**32 - 2, 2**32 - 1)


@dataclass(frozen=True)
class Typed:
    rule: dict
    names: tuple
    parts: dict

    def holds(self, clauses, x, y, result=None):
        """Evaluate previously type-checked two-U32 predicates over mathematical integers."""
        inputs = dict(zip(self.names, (x, y)))
        operations = dict(add=operator.add, sub=operator.sub, mul=operator.mul, div=operator.floordiv,
                          mod=operator.mod, min=min, max=max, implies=lambda a, b: not a or b,
                          **{k: getattr(operator, k) for k in ("eq", "ne", "lt", "le", "gt", "ge")})

        def evaluate(node):
            if type(node) in (int, bool):
                return node
            op, value = next(iter(node.items()))
            if op in ("arg", "old"):
                return inputs[value]
            if op in ("new", "result"):
                return result
            if op == "not":
                return not evaluate(value)
            if op in ("and", "or"):
                return (all if op == "and" else any)(map(evaluate, value))
            return operations[op](*map(evaluate, value))
        return all(map(evaluate, clauses))


def case(run_dir, target, claim):
    receipt = hybrid._receipt(run_dir)
    evidence = repository_report.assurance(receipt)
    require(claim in evidence["endpoints"][target]["source"], "requires a replayed source claim")
    row, = [r for r in receipt["obligations"] if r["id"] == claim]
    check, = [c for c in row["checks"] if c["endpoint"] == target]
    package, name = target.split("::")
    require("scan/report.json" in receipt["artifacts"], "missing pinned scan")
    project = read(run_dir / "scan/report.json")["packages"][package]
    abi, = [item["abi"] for item in project["endpoints"] if item["name"] == name]
    require([a["type"] for a in abi["inputs"]] == ["u32", "u32"] and
            abi["outputs"] == ["u32"], "requires (u32,u32) -> u32")
    artifact = project["wasm"]
    wasm = (run_dir / "scan" / package / Path(artifact["path"]).name).resolve()
    require(wasm.is_relative_to(run_dir) and digest(wasm) == artifact["sha256"], "changed scanned Wasm")
    rule = row["predicate"]
    if "typed" in rule:
        text = rule["typed"]
        expr = Typed(text, tuple(a["name"] for a in abi["inputs"]), typed_rule.compile_parts(text, abi))
    else:
        op = formula.operation(rule["operation"], rule.get("formula"), None)
        expr = formula.expression(op.split("-")[1:] if op.startswith("expr-") else [op, "x", "y"])
        text = expr.text
    return wasm, expr, dict(endpoint=target, claim=claim, expression=text,
                            receipt=receipt["sha256"], frozen=check["frozen_sha256"],
                            wasm=artifact["sha256"], proof=check["proof_sha256"])


def generate(method, name, expr):
    identifier = r"[A-Za-z_][A-Za-z0-9_]*"
    require(re.fullmatch(identifier, name) and re.fullmatch(rf"(?:{identifier}\.)+{name}", method),
            "unsupported or mismatched method")
    prelude = (HERE / "Prelude.lean.in").read_text().replace("import ContractAeneas.Funs", "import SrblProof")
    method_proof = (HERE / "Method.lean.in").read_text().replace("soroban_sdk_aeneas_shim.Env", "soroban_sdk.env.Env")
    method_proof = method_proof.replace("@METHOD@", method).replace("@IDX@", "0").replace("@NAME@", name)
    if isinstance(expr, Typed):
        conditions = expr.parts["conditions"]
        post = expr.parts["postcondition"]
        failure = expr.parts["failure"]
        arguments = "a0 a1"
        theorem = "SourceRule.selected"
    else:
        conditions = expr.conditions
        post = f"r.val = {expr.term}"
        failure = None
        arguments = "x y"
        theorem = "ScalarRule.exact"
    x, y = arguments.split()
    premises = "".join(f" (h{i} : {p})" for i, p in enumerate(conditions))
    args = "".join(f" h{i}" for i in range(len(conditions)))
    call = f'invoke artifact "{name}" (encode {x}.bv) (encode {y}.bv)'
    header = f"theorem compiled_claim ({arguments} : Std.U32){premises} :"
    required = f"have required := {theorem} () {arguments}{args}"
    if failure:
        transfer = f"""
    {call} = some .trap ∧ trapReason code0 = .{failure} := by
  {required}
  rcases check0 () {arguments} with ok | ⟨failed, trapped⟩
  · rw [required] at ok
    exact False.elim ((WP.spec_fail _).mp ok)
  · exact ⟨trapped, Result.fail_injective (failed.symm.trans required)⟩
"""
    else:
        transfer = f"""
    ∃ r : Std.U32, ({post}) ∧ {call} = some (.returned (encode r.bv)) := by
  {required}
  rcases check0 () {arguments} with ok | ⟨failed, _⟩
  · exact WP.spec_exists (WP.spec_and required ok)
  · rw [failed] at required
    exact False.elim ((WP.spec_fail _).mp required)
"""
    return prelude + method_proof + "\n" + header + transfer + """
#audit_local_soroban_theorem compiled_claim
#emit_soroban_theorem_type compiled_claim
#assert_module_standard_axioms
"""


def candidate(expr):
    """Propose inputs only. Lean independently checks the exact guard."""
    if not isinstance(expr, Typed):
        return expr.example[:2]
    guards = expr.rule.get("requires", [])
    values = list(VALUES)
    for literal in re.findall(r"(?<![a-zA-Z0-9])([0-9]+) : Int", " ".join(expr.parts["conditions"])):
        n = int(literal)
        values.extend(k for k in (n, n - 1, n + 1) if 0 <= k < formula.LIMIT)
    for pair in itertools.product(dict.fromkeys(values[:64]), repeat=2):
        if expr.holds(guards, *pair):
            return pair
    return None


def verify(folder, out, target, claim, library=ROOT):
    here = library / "experiments/wasm/translation"
    wasm, expr, binding = case(folder, target, claim)
    receipt = hybrid._receipt(folder)
    row, = [r for r in receipt["obligations"] if r["id"] == claim]
    check, = [c for c in row["checks"] if c["endpoint"] == target]
    if isinstance(expr, Typed):
        require(check["theorem"] == "SourceRule.selected", "requires a typed theorem")
        conditions = expr.parts["conditions"]
    else:
        require(check["theorem"] == "ScalarRule.exact", "requires a scalar theorem")
        predicate = row["predicate"]
        expr = formula.parse(formula.operation(predicate["operation"], predicate.get("formula"), None), native=True)
        conditions = expr.conditions
    source = (folder / "source" / check["directory"] / "lean").resolve()
    require(source.is_relative_to(folder), "invalid source project")
    for path in [source / "SrblProof.lean", *source_replay.module_sources(source)]:
        require(receipt["artifacts"].get(str(path.relative_to(folder))) == digest(path), "unbound proof input")
    project = out / "replay"
    source_replay.replay(source, library, project, check["theorem"], {check["theorem"]: check["statement_sha256"]})
    require(digest(project / "SrblProof.lean") == binding["proof"], "different replayed proof")
    run(["wasm-tools", "validate", str(wasm)], project, out / "validate.log")
    proof = project / "Compiled.lean"
    proof.write_text(generate(check["root"], target.split("::")[1], expr))
    env = dict(os.environ, SRBL_WASM=str(wasm),
               LEAN_PATH=os.pathsep.join([str(project), str(library / ".lake/build/lib/lean")]))
    for module, src in (("Translation", here / "Translation.lean"), ("SrblProof", project / "SrblProof.lean")):
        run(["lake", "env", "lean", "-R", str(src.parent), "-o", module + ".olean", str(src)],
            project, out / (module + ".log"), env=env, timeout=300)
    log = out / "Compiled.log"
    run(["lake", "env", "lean", proof.name], project, log, env=env, timeout=300)
    pins = statement_hashes(log, ["compiled_claim"])
    require(digest(wasm) == binding["wasm"] and hybrid._receipt(folder)["sha256"] == binding["receipt"],
            "evidence changed during compilation")
    return dict(status="proved_under_assumptions", binding=binding, statements=pins,
                proof=digest(proof), interpreter=digest(here / "Translation.lean"),
                conditions=conditions, candidate=candidate(expr), host_correspondence="open",
                assumptions=["Faithful source extraction and unused Env shim.",
                             "Canonical U32 inputs, validated module, sufficient resources and successful instantiation.",
                             "Host-free export with supported instruction semantics."])


def _transfer(folder, destination, item, library=ROOT):
    if item["endpoint"] is None or not item["claim"]:
        item["reason"] = "missing requirement or target outside the selected inventory"
        return item
    destination.mkdir()
    item["directory"] = destination.name
    try:
        proof = (verify(folder, destination, item["endpoint"], item["claim"]) if library == ROOT else
                 verify(folder, destination, item["endpoint"], item["claim"], library=library))
        write_json(destination / "report.json", proof)
        item.update(status=proof["status"], binding=proof["binding"], statements=proof["statements"],
                    conditions=proof.get("conditions", []), candidate=proof.get("candidate"))
    except (ValueError, OSError, CheckError, subprocess.SubprocessError) as error:
        item["reason"] = str(error)
    return item


def domain_proof(conditions, witnesses=None):
    # Both source frontends use ABI order. Only compiler-generated terms
    # enter the theorem, never the serialized report or a user expression.
    require(conditions, "empty guard family")
    clauses = ["(" + " ∧ ".join(f"({term})" for term in group) + ")" if group else "True"
               for group in conditions]
    extra = ""
    if witnesses is not None:
        require(len(witnesses) == len(clauses), "missing witnesses")
        for i, (pair, clause) in enumerate(zip(witnesses, clauses)):
            require(pair and len(pair) == 2 and all(type(n) is int and 0 <= n < formula.LIMIT for n in pair),
                    f"no canonical input witness for guard {i}")
            extra += f"""
theorem guard_inhabited_{i} : ∃ a0 a1 : Std.U32,
    let x := a0
    let y := a1
    {clause} := by
  exact ⟨⟨{pair[0]}⟩, ⟨{pair[1]}⟩, by decide⟩
#audit_local_soroban_theorem guard_inhabited_{i}
#emit_soroban_theorem_type guard_inhabited_{i}
"""
    return f"""import Aeneas
import SorobanLean.ProofAudit
open Aeneas Aeneas.Std
theorem input_coverage (a0 a1 : Std.U32) :
    let x := a0
    let y := a1
    {" ∨ ".join(clauses)} := by
  dsimp only <;> first | trivial | omega
#audit_local_soroban_theorem input_coverage
#emit_soroban_theorem_type input_coverage
{extra}#assert_module_standard_axioms
"""


def check_domains(rows, out):
    if not rows or any(item["status"] != "proved_under_assumptions" for item in rows):
        return dict(status="open", reason="missing replayed compiled requirement")
    require(len({item["binding"]["wasm"] for item in rows}) == 1, "different artifacts for one endpoint")
    directory = out / rows[0]["directory"]
    project = directory / "replay"
    proof = project / "Domains.lean"
    witnesses = [item.get("candidate") for item in rows]
    log = directory / "Domains.log"
    try:
        proof.write_text(domain_proof([item["conditions"] for item in rows], witnesses))
        run(["lake", "env", "lean", proof.name], project, log, timeout=120)
        pins = statement_hashes(log, ["input_coverage", *[f"guard_inhabited_{i}" for i in range(len(rows))]])
    except (CheckError, subprocess.SubprocessError) as error:
        return dict(status="open", reason=str(error))
    return dict(status="covered", witnesses=witnesses, statements=pins, proof=digest(proof),
                directory=directory.name, claims=[item["claim"] for item in rows])


def batch(folder, out, jobs=1, require_total=False, library=ROOT):
    """Preserve every requirement and inventory gap, including missing targets."""
    receipt = hybrid._receipt(folder)
    inventory = sorted(set(receipt["repository"]["inventory"]))
    rows = []
    for row in receipt["obligations"]:
        for target in sorted(set(row["entrypoints"])) or [None]:
            rows.append(dict(endpoint=target, claim=row["id"], status="open"))
    covered = {item["endpoint"] for item in rows}
    rows.extend(dict(endpoint=name, claim=None, status="no_requirement")
                for name in inventory if name not in covered)
    require(1 <= jobs <= 8, "expected 1 to 8 workers")
    requests = [(i, dict(item)) for i, item in enumerate(rows)
                if item["endpoint"] is None or item["endpoint"] in inventory]
    for item in rows:
        if item["endpoint"] is not None and item["endpoint"] not in inventory:
            item["reason"] = "target outside the selected inventory"
    if jobs == 1:
        for index, item in requests:
            rows[index] = _transfer(folder, out / str(index), item, library=library)
            write_json(out / "progress.json", rows)
    else:
        with ProcessPoolExecutor(max_workers=jobs) as pool:
            futures = {pool.submit(_transfer, folder, out / str(i), item, library=library): i for i, item in requests}
            for task in as_completed(futures):
                rows[futures[task]] = task.result()
                write_json(out / "progress.json", rows)
    domains = {}
    if require_total:
        for name in inventory:
            domains[name] = check_domains([r for r in rows if r["endpoint"] == name], out)
    passed = {name for name in inventory if all(item["status"] == "proved_under_assumptions"
              for item in rows if item["endpoint"] == name)}
    complete = bool(inventory) and len(passed) == len(inventory) and receipt["exit_code"] == 0 and all(
        item["status"] == "proved_under_assumptions" for item in rows)
    complete = complete and all(entry["status"] == "covered" for entry in domains.values())
    require(hybrid._receipt(folder)["sha256"] == receipt["sha256"], "repository receipt changed")
    return dict(status="proved_under_assumptions" if complete else "incomplete",
                inventory=inventory, endpoints_with_all_compiled_claims=sorted(passed),
                require_total=require_total, input_coverage=domains,
                receipt=receipt["sha256"], host_correspondence="open", claims=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("run", "out"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--endpoint")
    parser.add_argument("--claim")
    parser.add_argument("--jobs", type=int, choices=range(1, 9), default=1)
    parser.add_argument("--all", action="store_true", help="check the entire selected inventory")
    parser.add_argument("--require-total", action="store_true", help="prove guard coverage of every U32 input pair")
    args = parser.parse_args()
    if (args.all and (args.endpoint or args.claim)) or (not args.all and
            (args.require_total or args.jobs != 1 or not args.endpoint or not args.claim)):
        parser.error("specify --all [--require-total] [--jobs N] or both --endpoint and --claim")
    out = args.out.resolve()
    out.mkdir(parents=True)
    try:
        result = (batch(args.run.resolve(), out, args.jobs, args.require_total) if args.all else
                  verify(args.run.resolve(), out, args.endpoint, args.claim))
    except (ValueError, OSError, CheckError, subprocess.SubprocessError) as error:
        result = dict(status="incomplete", error=str(error))
    write_json(out / "report.json", result)
    print(result["status"], result.get("error", ""))
    sys.exit(0 if result["status"] == "proved_under_assumptions" else 3)
