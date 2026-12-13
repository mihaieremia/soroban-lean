"""Find a small input and prove the exact negation of a typed scalar rule.

The search is incomplete. Only closed Lean proofs against the generated
method can establish a refutation. The caller must replay the final proof.
"""
from itertools import islice, product
import re
import subprocess

from . import lean_env
from .execution import CheckError, digest, lean_inputs, require, run
from .lean import PROOF_FILE, compare_statements, signature_hashes, theorem_commands
from .manifest import IDENT
from .typed_rule import compile_rule


_TARGET = "SourceRule.selected"
_NEGATION = "TypedRule.refuted"
_LIMIT = 24


def _values(arg, guards):
    ty = arg["type"]
    if ty == "bool":
        return [False, True]
    signed = ty[0] == "i"
    width = int(ty[1:])
    edge = 2 ** (width - signed)
    low, high = -edge if signed else 0, edge - 1
    hints = []

    # Bias samples toward boundaries of simple guards. Lean checks the full
    # premises for each input, even when the heuristic missed a condition.
    def visit(guard):
        if not isinstance(guard, dict):
            return
        op, args = next(iter(guard.items()))
        if op == "and":
            for child in args:
                visit(child)
        elif op in ("eq", "ne", "le", "lt", "ge", "gt"):
            for key, n, direction in ((*args, 1), (*reversed(args), -1)):
                if key in ({"arg": arg["name"]}, {"old": arg["name"]}) and type(n) is int:
                    delta = direction if op in ("gt", "ge", "ne") else -direction
                    if op in ("gt", "lt", "ne"):
                        hints.append(n + delta)
                    hints.extend([n, n + delta, n - delta])

    for guard in guards:
        visit(guard)
    ordered = [*hints, 0, 1, -1, 2, -2, low, high, 10]
    return list(dict.fromkeys(n for n in ordered if low <= n <= high))


def samples(rule, abi):
    args = abi["inputs"]
    if len(args) > 8 or any(not isinstance(a["type"], str)
                            or not re.fullmatch(r"[ui](32|64|128)|bool", a["type"]) for a in args):
        return []
    choices = [_values(a, rule.get("requires", [])) for a in args]
    if not choices:
        return [()]
    # Exercise every argument first, including both orders of a pair.
    candidates = []
    for i in range(8):
        for offset in (0, 1, -1):
            candidates.append(tuple(vals[(i + j * offset) % len(vals)]
                                    for j, vals in enumerate(choices)))
    candidates.extend(islice(product(*choices), _LIMIT))
    return list(dict.fromkeys(candidates))[:_LIMIT]


def _specialize(rule, abi, root, inputs):
    values = []
    for a, n in zip(abi["inputs"], inputs, strict=True):
        ty = a["type"]
        if ty == "bool":
            values.append("true" if n else "false")
        else:
            literal = f"({n})" if n < 0 else str(n)
            values.append(f"({literal}#{ty})")
    args = " ".join(["()", *values])
    premises = " (by decide +kernel)" * len(rule.get("requires", []))
    start = f"have observed := valid {args}{premises}"
    if "fails" in rule:
        yield "unexpected_success", [
            start, f"have success : WP.spec ({root} {args}) (fun _ => True) := by",
            "  change WP.spec (ok _) _", "  rw [WP.spec_ok]", "  trivial",
            "rw [observed, WP.spec_fail] at success", "exact success"]
        yield "wrong_failure", [start, "change Result.fail _ = Result.fail _ at observed",
                                "have mismatch := Result.fail_injective observed", "contradiction"]
    else:
        yield "postcondition", [start, "change WP.spec (ok _) _ at observed",
                                "rw [WP.spec_ok] at observed", "exact absurd observed (by decide +kernel)"]
        yield "unexpected_failure", [start, "change WP.spec (fail _) _ at observed",
                                     "rw [WP.spec_fail] at observed", "exact observed"]


def _search(signature, cases):
    lines = [signature, "set_option linter.unusedTactic false",
             "set_option linter.unreachableTactic false",
             f"example : ¬ {_TARGET} := by", "  intro valid", "  first"]
    for i, (_, _, body) in enumerate(cases):
        lines.append("  | " + body[0])
        lines.extend("    " + line for line in body[1:-1])
        lines.extend([f'    trace "SRBL_TYPED_WITNESS {i}"', "    " + body[-1]])
    return "\n".join(lines) + "\n"


def counterexample(rule, abi, root, path, expected, lean, out, *, context=None):
    """Return a checked witness record or None if no sample proves a violation."""
    require(isinstance(root, str) and IDENT.fullmatch(root), "invalid typed witness root")
    claim = compile_rule(rule, abi)["proposition"].replace("{root}", root)
    signature = path.read_text()
    require(signature.endswith(f"def {_TARGET} : Prop :=\n  {claim}\n") and set(expected) == {_TARGET},
            "typed witness differs from the frozen source rule")
    inputs = samples(rule, abi)
    if not inputs or "soroban_sdk_aeneas_shim." in claim:
        return None
    work = out / "typed-probe"
    work.mkdir()
    pins = digest(path), lean_inputs(lean)
    cases = [(xs, outcome, steps) for xs in inputs
             for outcome, steps in _specialize(rule, abi, root, xs)]
    probe = work / "Probe.lean"
    log = work / "probe.log"
    probe.write_text(_search(signature, cases))
    try:
        lean_env.check(run, lean, ["--root", work, probe], log, 90, context)
    except (CheckError, subprocess.TimeoutExpired):
        return None
    marks = re.findall(r"^SRBL_TYPED_WITNESS (\d+)$", log.read_text(), re.M)
    require(len(marks) == 1 and int(marks[0]) < len(cases), "ambiguous typed witness")
    values, outcome, body = cases[int(marks[0])]
    # Freeze the complete expanded negation independently, rather than a
    # reference to a constant whose definition could change across projects.
    definitions = work / "Signatures.lean"
    definitions.write_text(signature + f"\ndef {_NEGATION} : Prop := ¬ ({claim})\n")
    types = signature_hashes(definitions, [_TARGET, _NEGATION], lean, work, context=context)
    require(types[_TARGET] == expected[_TARGET], "original typed rule changed")
    proof = out / "Counterexample.lean"
    text = signature + f"""
open Lean in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdxFor? `{root} | throwError "missing method"
  unless env.header.moduleNames[idx.toNat]! == `EndpointScan.Funs do
    throwError "expected the generated method"

theorem {_NEGATION} : ¬ ({claim}) := by
  intro valid
"""
    text += "".join("  " + line + "\n" for line in body)
    text += theorem_commands([_NEGATION], True) + "\n#assert_module_standard_axioms\n"
    proof.write_text(text)
    scratch = work / PROOF_FILE
    scratch.write_text(text)
    final = out / "counterexample.log"
    lean_env.check(run, lean, ["--root", work, scratch], final, 90, context)
    compare_statements(final, [_NEGATION], types)
    require(pins == (digest(path), lean_inputs(lean)) and proof.read_text() == scratch.read_text() == text,
            "typed witness inputs changed during verification")
    return dict(inputs=list(values), outcome=outcome, theorem=_NEGATION,
                negation_sha256=types[_NEGATION], proof=proof.name)
