"""Draft and recognize arithmetic rules for direct, pure u32 methods."""
import json
from pathlib import Path
import re
import tempfile

from . import fee_rule, formula, lean_env
from .execution import require, run, write_json
from .lean import statement_hashes, theorem_commands
from .manifest import load

OPERATIONS = ("min", "max")
NAME = re.compile(r"[A-Za-z_][A-Za-z0-9_]*")


def template(module, root, endpoint, operation, source, *, native=False):
    require((formula.supported(operation) or fee_rule.parameters(operation)) and source.strip(),
            "specify an attributed scalar expression or a fee rule with scale 2 through 4294967295")
    require(all(NAME.fullmatch(n) for n in [module, endpoint, *root.split(".")])
            and root.endswith("." + endpoint), "expected a direct generated method")
    if fee_rule.parameters(operation):
        return fee_rule.rule(module, root, endpoint, operation, source)
    if operation not in OPERATIONS:
        return formula.rule(module, root, endpoint, operation, source, native=native)
    statement = f"{endpoint} succeeds and returns the {operation} of both u32 inputs."
    common = dict(id=f"u32-{operation}", kind="rule", endpoints=[endpoint], statement=statement)
    goal = dict(**common, requires=["extracted_source"], source=source,
                inputs="Every pair of u32 arguments in ABI order.", observations=["returned u32"],
                assumptions=["The extracted method uses no host effects. Env is modeled by Unit."],
                failure="Failure is forbidden.", witness="All inputs succeed, including (0, 0).")
    name = "ScalarRule.exact"
    prop = dict(**common, theorem=name)
    header = f"""import {module}
import SorobanLean.ProofAudit
open Aeneas Aeneas.Std Result

"""
    claim = f"""∀ (env : soroban_sdk_aeneas_shim.Env) (x y : Std.U32),
    {root} env x y ⦃ result => result.val = {operation} x.val y.val ⦄"""
    # An empty Env would make a universal proposition vacuous.
    signature = header + "example : soroban_sdk_aeneas_shim.Env = Unit := rfl\n\n"
    signature += f"def {name} : Prop :=\n  {claim}\n"
    proof = header + f"""theorem {name} : {claim} := by
  intro env x y
  unfold {root}
  split <;> simp [WP.spec_ok, WP.uncurry'] <;> scalar_tac
"""
    return prop, goal, signature, proof


def draft(args):
    home, manifest = load(args.manifest)
    require(manifest.get("package") and not manifest["properties"] and not manifest.get("statement_lock"),
            "use an empty scaffold from srbl init --soroban-lean")
    out = args.out.resolve()
    require(out.is_relative_to(home), "place the new rule directory inside the project")
    rows = json.loads(args.inventory.read_text())
    matches = [r for r in rows if r["name"] == args.endpoint and r["local"] and r["public"]]
    require(len(matches) == 1 and len(matches[0]["lean_candidates"]) == 1,
            "select one unambiguous extracted method")
    operation = args.operation
    scale = getattr(args, "denominator", None)
    expr, sample = getattr(args, "formula", None), getattr(args, "observation", None)
    if operation.startswith("fee-"):
        require(expr is None and sample is None, "fee rules use a fixed shape and witness")
        operation += f"-{scale}"
    else:
        require(scale is None, "--denominator applies only to fee rules")
        operation = formula.operation(operation, expr, sample)
    prop, goal, signature, proof = template(manifest["module"], matches[0]["lean_candidates"][0],
                                            args.endpoint, operation, args.source)
    out.mkdir(parents=True)
    manifest.update(properties=[prop], proof=(out / "Proof.lean").relative_to(home).as_posix())
    write_json(out / "candidate.json", manifest)
    write_json(out / "goals.json", dict(format="srbl-goals-v1", package=manifest["package"], goals=[goal]))
    (out / "Signatures.lean").write_text(signature)
    (out / "TypesExternal.lean").write_text("import Aeneas\nabbrev soroban_sdk_aeneas_shim.Env := Unit\n")
    (out / "Proof.lean").write_text(proof)
    return dict(status="review_required", directory=str(out),
                next_action="Copy candidate.json next to the original manifest, run srbl statements, "
                            "then reference the new statement lock in the copy and run srbl qualify.")


def recognize(manifest, goals, signatures, provenance, *, require_lock=True):
    if (len(goals["goals"]) != 1 or len(manifest["properties"]) != 1
            or not signatures.is_file() or (require_lock and not manifest.get("statement_lock"))):
        return None
    goal = goals["goals"][0]
    op = goal["id"].removeprefix("u32-")
    ep = goal["endpoints"][0]
    entry = provenance["endpoints"].get(ep)
    fee = fee_rule.parameters(op)
    if not entry or entry["kind"] != "original" or not entry["abi"]:
        return None
    if not fee:
        if not formula.supported(op):
            return None
        # A statement lock covers the universal rule, not the extra example
        # in a generated proof. Only the refutation path may use a conflicting row.
        expression = formula.parse(op)
        if require_lock and expression.observation and expression.observation[2] != expression.expected:
            return None
    abi = entry["abi"]
    outputs = [{"tuple": {"value_types": ["u32", "u32"]}}] if fee else ["u32"]
    if ([a["type"] for a in abi["inputs"]] != ["u32", "u32"] or abi["outputs"] != outputs
            or abi["name"] != ep):
        return None
    if fee and [a["name"] for a in abi["inputs"]] != ["amount", "rate"]:
        return None
    prop, expected, signature, _ = template(manifest["module"], entry["root"], ep, op, goal["source"])
    if (manifest["properties"] == [prop] and goal == expected
            and signatures.read_bytes() == signature.encode()):
        return dict(shape=f"u32_{op}_v1", computation=entry["root"], name=prop["theorem"])


def counterexample(module, audit, goal, lean, out, *, native=False, context=None):
    """Prove a separating pair against the original generated definition."""
    root = audit["computation"]
    operation = goal["id"].removeprefix("u32-")
    _, _, signature, _ = template(module, root, goal["endpoints"][0], operation, goal["source"], native=native)
    if native:
        signature = signature.replace("soroban_sdk_aeneas_shim.Env", "soroban_sdk.env.Env")
    if fee_rule.parameters(operation):
        inputs, expected, opposite, body = fee_rule.witness(root, operation)
    elif operation not in OPERATIONS:
        if formula.parse(operation).observation:
            sample = formula.witness(root, operation, native=native)
        else:
            probe_log = out / "probes.log"
            with tempfile.TemporaryDirectory(prefix="srbl-probes-") as work:
                path = Path(work) / "Probes.lean"
                path.write_text(formula.probes(module, root))
                lean_env.check(run, lean, ["--root", work, path], probe_log, 90, context)
            sample = formula.candidate(root, operation, probe_log.read_text(), native=native)
        if sample is None:
            return None
        inputs, expected, opposite, body = sample
    else:
        inputs = [2, 1]
        expected, opposite = (1, 2) if operation == "min" else (2, 1)
        body = f"""  have observed := valid () (⟨2#32⟩ : Std.U32) (⟨1#32⟩ : Std.U32)
  have computed : {root} () (⟨2#32⟩ : Std.U32) (⟨1#32⟩ : Std.U32) =
      ok (⟨{opposite}#32⟩ : Std.U32) := by rfl
  rw [computed, WP.spec_ok] at observed
  change ({opposite} : Nat) = {expected} at observed
  omega
"""
    name = "ScalarRule.refuted"
    proof = signature + f"""
open Lean in
run_cmd do
  let env ← getEnv
  let some (.defnInfo spec) := env.constants.map₂.find? `ScalarRule.exact
    | throwError "expected the selected local proposition"
  unless spec.value.getUsedConstants.contains `{root} do
    throwError "proposition omits the generated method"
  let some idx := env.getModuleIdxFor? `{root} | throwError "missing method"
  unless env.header.moduleNames[idx.toNat]! == `{module}.Funs do
    throwError "method is not the generated definition"

theorem {name} : ¬ ScalarRule.exact := by
  intro valid
""" + body + theorem_commands([name], True) + "\n#assert_module_standard_axioms\n"
    log = out / "counterexample.log"
    (out / "Counterexample.lean").write_text(proof)
    with tempfile.TemporaryDirectory(prefix="srbl-counterexample-") as work:
        path = Path(work) / "Counterexample.lean"
        path.write_text(proof)
        lean_env.check(run, lean, ["--root", work, path], log, 90, context)
    return dict(inputs=inputs, expected=expected, observed=opposite, theorem=name,
                negation_sha256=statement_hashes(log, [name])[name], proof="Counterexample.lean")
