"""Small two-input arithmetic language. No user text is pasted into Lean."""
from dataclasses import dataclass
import json
import re

from .execution import CheckError, require
from .goals import unique_object
from .manifest import shape

OPS = {"add": "+", "sub": "-", "mul": "*", "min": "min", "max": "max"}
LIMIT = 2**32


@dataclass(frozen=True)
class Formula:
    text: str
    term: str
    conditions: tuple
    observation: tuple | None
    expected: int


def operation(name, formula, observation):
    """Encode the closed grammar and optional trace in a stable v1 goal ID."""
    if name == "expr":
        require(isinstance(formula, str) and len(formula) <= 256, "supply --formula, e.g. add(min(x,y),x)")
        compact = "".join(formula.split())
        name = "expr-" + "-".join(re.findall("[a-z]+", compact))
        require(parse(name).text == compact, "expected a binary formula using x and y")
    else:
        require(formula is None, "--formula requires --operation expr")
    if observation:
        row = json.loads(observation.read_text(), object_pairs_hook=unique_object)
        shape(row, ("inputs", "observed"), "observation")
        inputs = row["inputs"]
        require(isinstance(inputs, list) and len(inputs) == 2, "supply two inputs in ABI order")
        values = [*inputs, row["observed"]]
        require(all(type(v) is int and 0 <= v < LIMIT for v in values), "expected u32 inputs and observed output")
        name += "-at-" + "-".join(map(str, values))
    parse(name)
    return name


def parse(name):
    """Use one traversal for domain conditions, the Lean expression and the proposed observation."""
    base, marker, trace = name.partition("-at-")
    sample = None
    if marker:
        require(re.fullmatch(r"[0-9]{1,10}(-[0-9]{1,10}){2}", trace), "expected two inputs and an output")
        sample = tuple(map(int, trace.split("-")))
        require(max(sample) < LIMIT and "-".join(map(str, sample)) == trace, "expected canonical u32 values")
    tokens = base.split("-")[1:] if base.startswith("expr-") else [base, "x", "y"]
    require(3 <= len(tokens) <= 31 and tokens[0] in OPS, "use at most 15 binary min/max/add/sub/mul calls")
    conditions = []

    def node():
        require(tokens, "incomplete formula")
        op = tokens.pop(0)
        if op in ("x", "y"):
            value = sample[int(op == "y")] if sample else 0
            return op, op + ".val", value
        require(op in OPS, "unknown formula operand")
        a, lhs, x = node()
        b, rhs, y = node()
        value = {"min": min(x, y), "max": max(x, y), "add": x + y, "mul": x * y, "sub": x - y}[op]
        require(0 <= value < LIMIT, "observation outside the formula domain")
        if op in ("min", "max"):
            term = f"({op} {lhs} {rhs})"
        else:
            term = f"({lhs} {OPS[op]} {rhs})"
            conditions.append(f"{rhs} ≤ {lhs}" if op == "sub" else f"{term} ≤ Std.U32.max")
        return f"{op}({a},{b})", term, value

    text, term, expected = node()
    require(not tokens, "extra operands in formula")
    return Formula(text, term, tuple(dict.fromkeys(conditions)), sample, expected)


def supported(name):
    try:
        parse(name)
        return True
    except CheckError:
        return False


def compute(root, x, y, result):
    return f"""{root} () {x}#u32 {y}#u32 ⦃ r => r.val = {result} ⦄ := by
    unfold {root}
    repeat' first | split | simp only [bind_ok, WP.spec_ok] | step
    all_goals scalar_tac"""


def rule(module, root, endpoint, operation, source):
    expression = parse(operation)
    domain = " and ".join(expression.conditions) or "all inputs"
    statement = f"{endpoint} succeeds and returns {expression.text} on its u32 domain ({domain})."
    common = dict(id="u32-" + operation, kind="rule", endpoints=[endpoint], statement=statement)
    witness = "Zero inputs satisfy every intermediate bound and return zero."
    observation = ""
    if expression.observation:
        a, b, result = expression.observation
        witness += f" Supplied observation ({a}, {b}) returns {result}."
        observation = "example : " + compute(root, a, b, result)
    goal = dict(**common, requires=["extracted_source"], source=source,
                inputs=f"Two u32 values x and y in ABI order. Domain is {domain}.",
                assumptions=["The method uses no host effects. Env is modeled by Unit."],
                observations=["returned u32"], failure="No failure in the stated domain.", witness=witness)
    name = "ScalarRule.exact"
    header = f"""import {module}
import SorobanLean.ProofAudit
open Aeneas Aeneas.Std Result

"""
    hypotheses = "".join(f"{h} →\n    " for h in expression.conditions)
    claim = f"""∀ (env : soroban_sdk_aeneas_shim.Env) (x y : Std.U32),
    {hypotheses}{root} env x y ⦃ result => result.val = {expression.term} ⦄"""
    signature = header + f"""example : soroban_sdk_aeneas_shim.Env = Unit := rfl
def {name} : Prop :=
  {claim}
"""
    proof = header + f"""example : {compute(root, 0, 0, 0)}
{observation}
theorem {name} : {claim} := by
  intro env x y
  intros
  unfold {root}
  repeat' first | split | simp only [bind_ok, WP.spec_ok] | step
  all_goals scalar_tac
"""
    return dict(**common, theorem=name), goal, signature, proof


def witness(root, operation):
    expression = parse(operation)
    if not expression.observation:
        return None
    x, y, observed = expression.observation
    expected = expression.expected
    if expected == observed:
        return None
    hypotheses = " (by scalar_tac)" * len(expression.conditions)
    body = f"""  have observed := valid () {x}#u32 {y}#u32{hypotheses}
  have computed : {compute(root, x, y, observed)}
  obtain ⟨r, hr, hs⟩ := WP.spec_exists (WP.spec_and computed observed)
  have impossible := hr.symm.trans hs
  change ({observed} : Nat) = {expected} at impossible
  exact (by decide : ({observed} : Nat) ≠ {expected}) impossible
"""
    return [x, y], expected, observed, body


def probes(module, root):
    """Suggest outputs from reduced Aeneas terms. Only a separate proof can confirm one."""
    lines = [f"""import {module}
open Aeneas Aeneas.Std Result
open Lean Meta Elab Tactic
set_option linter.unusedTactic false
"""]
    for x, y in ((0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (1, 2), (3, 7), (7, 3)):
        call = f"{root} () {x}#u32 {y}#u32"
        lines.append(f"""example : {call} = {call} := by
  conv_lhs => simp [{root}, bind_ok]
  run_tac
    let lhs := (← getMainTarget).appFn!.appArg!
    let norm ← withTransparency .all <| reduce lhs
    if let some ret := norm.find? (fun e => e.isAppOf ``Data.Coinductive.ITreeF.ret) then
      let n ← mkAppM ``UScalar.val #[ret.appArg!]
      logInfo m!"srbl-sample {x} {y} {{← reduce n}}"
  simp [{root}, bind_ok]
""")
    return "\n".join(lines)


def candidate(root, operation, log):
    for x, y, value in re.findall(r"^srbl-sample ([0-9]+) ([0-9]+) ([0-9]+)$", log, re.M):
        try:
            sample = witness(root, f"{operation}-at-{x}-{y}-{value}")
        except CheckError:  # Outside the expression's domain or u32 range.
            continue
        if sample:
            return sample
