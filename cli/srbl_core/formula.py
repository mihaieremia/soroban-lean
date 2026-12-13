"""Small two-input arithmetic language. No user text is pasted into Lean."""
from dataclasses import dataclass
import json
import operator
import re

from .execution import CheckError, require
from .goals import unique_object
from .manifest import shape

OPS = {"add": "+", "sub": "-", "mul": "*", "min": "min", "max": "max"}
COMPARE = {"iflt": ("<", operator.lt), "ifle": ("≤", operator.le), "ifeq": ("=", operator.eq)}
BINARY = {"add": operator.add, "sub": operator.sub, "mul": operator.mul, "min": min, "max": max}
LIMIT = 2**32
PAIRS = ((0, 0), (0, 1), (1, 0), (1, 1), (2, 1), (1, 2), (3, 7), (7, 3))


@dataclass(frozen=True)
class Formula:
    text: str
    term: str
    conditions: tuple
    observation: tuple | None
    expected: int
    example: tuple


@dataclass(frozen=True)
class Node:
    op: str
    text: str
    term: str
    bounds: tuple = ()
    args: tuple = ()

    def evaluate(self, x, y):
        if not self.args:
            return x if self.op == "x" else y if self.op == "y" else int(self.op)
        left, right = (a.evaluate(x, y) for a in self.args[:2])
        if self.op in COMPARE:
            branch = 2 if COMPARE[self.op][1](left, right) else 3
            return self.args[branch].evaluate(x, y)
        result = BINARY[self.op](left, right)
        require(0 <= result < LIMIT, "observation outside the formula domain")
        return result


def expression(tokens):
    require(3 <= len(tokens) <= 61 and tokens[0] in (*OPS, *COMPARE)
            and sum(t in OPS or t in COMPARE for t in tokens) <= 15, "use at most 15 calls")

    def node():
        require(tokens, "incomplete formula")
        op = tokens.pop(0)
        if op in ("x", "y"):
            return Node(op, op, op + ".val")
        if re.fullmatch("0|[1-9][0-9]{0,9}", op):
            require(int(op) < LIMIT, "literal exceeds u32")
            return Node(op, op, f"({op} : Nat)")
        require(op in OPS or op in COMPARE, "unknown formula operand")
        args = tuple(node() for _ in range(4 if op in COMPARE else 2))
        left, right = args[:2]
        bounds = left.bounds + right.bounds
        lhs, rhs = left.term, right.term
        if op in COMPARE:
            guard = f"({lhs} {COMPARE[op][0]} {rhs})"
            yes, no = args[2:]
            term = f"(if {guard} then {yes.term} else {no.term})"
            bounds += tuple(f"({guard} → {b})" for b in yes.bounds)
            bounds += tuple(f"(¬ {guard} → {b})" for b in no.bounds)
        elif op in ("min", "max"):
            term = f"({op} {lhs} {rhs})"
        else:
            term = f"({lhs} {OPS[op]} {rhs})"
            bounds += (f"{rhs} ≤ {lhs}" if op == "sub" else f"{term} ≤ Std.U32.max",)
        return Node(op, f"{op}({','.join(a.text for a in args)})", term, bounds, args)

    expr = node()
    require(not tokens, "extra operands in formula")
    return expr


def operation(name, formula, observation):
    """Encode the closed grammar and optional trace in a stable v1 goal ID."""
    compact = None
    if name == "expr":
        require(isinstance(formula, str) and len(formula) <= 256, "supply --formula, e.g. add(min(x,y),x)")
        require(not re.search(r"[0-9]\s+[0-9]", formula), "use decimal integers without spaces")
        compact = "".join(formula.split())
        name = "expr-" + "-".join(re.findall("[a-z]+|[0-9]+", compact))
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
    parsed = parse(name)
    require(compact is None or parsed.text == compact, "expected a formula using x, y and u32 literals")
    return name


def _guarded(node, order=(), strict=()):
    """Sufficient arithmetic coverage for explicit total u32 rules.

    Facts are syntactic inequalities on the active path. Every intermediate
    also has to fit. Unsupported implications stay open for a separate proof.
    """
    if not node.args:
        return True
    left, right = node.args[:2]
    if not all(_guarded(arg, order, strict) for arg in (left, right)):
        return False
    a, b = left.text, right.text
    if node.op in COMPARE:
        yes, no = node.args[2:]
        forward, backward = ((a, b),), ((b, a),)
        return (_guarded(yes, order + forward + (backward if node.op == "ifeq" else ()),
                         strict + (forward if node.op == "iflt" else ())) and
                _guarded(no, order + (backward if node.op != "ifeq" else ()),
                         strict + (backward if node.op == "ifle" else ())))
    if node.op == "sub":
        return b == "0" or a == b or (b, a) in order
    if node.op == "add":
        # A strict upper bound by any other u32 leaves room for one.
        return "0" in (a, b) or any((a, b) in ((lo, "1"), ("1", lo)) for lo, _ in strict)
    if node.op == "mul":
        return bool({"0", "1"}.intersection((a, b)))
    return node.op in ("min", "max")


def parse(name, *, native=False):
    """Use one traversal for domain conditions, the Lean expression and the proposed observation."""
    base, marker, trace = name.partition("-at-")
    sample = None
    if marker:
        require(re.fullmatch(r"[0-9]{1,10}(-[0-9]{1,10}){2}", trace), "expected two inputs and an output")
        sample = tuple(map(int, trace.split("-")))
        require(max(sample) < LIMIT and "-".join(map(str, sample)) == trace, "expected canonical u32 values")
    tokens = base.split("-")[1:] if base.startswith("expr-") else [base, "x", "y"]
    literals = [int(t) for t in tokens if re.fullmatch("[0-9]{1,10}", t) and int(t) < LIMIT]
    expr = expression(tokens)
    # Native proofs must then prove success for *all* inputs. Keep legacy
    # manifest statements unchanged, including their explicit hypotheses.
    bounds = () if native and _guarded(expr) else expr.bounds
    # A concrete domain witness is mandatory. The observation can supply one
    # when none of the bounded probes fits a more restrictive domain.
    expected = expr.evaluate(*sample[:2]) if sample else None
    pairs = list(PAIRS)
    for n in dict.fromkeys(literals + [LIMIT - 1]):
        pairs.extend(((n, 0), (0, n), (n, n)))
    if sample:
        pairs.append(sample[:2])
    for x, y in pairs:
        try:
            result = expr.evaluate(x, y)
        except CheckError:
            continue
        return Formula(expr.text, expr.term, tuple(dict.fromkeys(bounds)), sample,
                       result if expected is None else expected, (x, y, result))
    raise CheckError("no in-domain witness found, supply a valid --observation")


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


def rule(module, root, endpoint, operation, source, *, native=False):
    expression = parse(operation, native=native)
    domain = " and ".join(expression.conditions) or "all inputs"
    statement = f"{endpoint} succeeds and returns {expression.text} on its u32 domain ({domain})."
    common = dict(id="u32-" + operation, kind="rule", endpoints=[endpoint], statement=statement)
    x, y, value = expression.example
    witness = ("Zero inputs satisfy every intermediate bound and return zero." if expression.example == (0, 0, 0)
               else f"Inputs ({x}, {y}) satisfy the domain and return {value}.")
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
    if expression.conditions and re.search(r"[0-9]|if", expression.text):
        domain_claim = " ∧ ".join(expression.conditions)
        signature += f"""example : ∃ x y : Std.U32, {domain_claim} := by
  refine ⟨{x}#u32, {y}#u32, ?_⟩
  scalar_tac
"""
    proof = header + f"""example : {compute(root, x, y, value)}
{observation}
theorem {name} : {claim} := by
  intro env x y
  intros
  unfold {root}
  repeat' first | split | simp only [bind_ok, WP.spec_ok] | step
  all_goals scalar_tac
"""
    return dict(**common, theorem=name), goal, signature, proof


def witness(root, operation, *, native=False):
    expression = parse(operation, native=native)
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
    for x, y in PAIRS:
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


def candidate(root, operation, log, *, native=False):
    for x, y, value in re.findall(r"^srbl-sample ([0-9]+) ([0-9]+) ([0-9]+)$", log, re.M):
        try:
            sample = witness(root, f"{operation}-at-{x}-{y}-{value}", native=native)
        except CheckError:  # Outside the expression's domain or u32 range.
            continue
        if sample:
            return sample
