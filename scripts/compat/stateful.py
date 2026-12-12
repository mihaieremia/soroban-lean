"""Lean replay for one toy Nat register. No contract, artifact or user code inputs."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


HERE = Path(__file__).resolve().parent
MATCHES = {"replace": "latest", "accumulate": "total"}


def natural(value):
    n = int(value)
    if n < 0:
        raise argparse.ArgumentTypeError("expected a natural number")
    return n


def certificate(update, rule, initial, calls):
    """Python proposes the observations. Lean checks both and the selected conclusion."""
    state = initial
    for value in calls:
        state = value if update == "replace" else state + value
    expected = (calls[-1] if calls else initial) if rule == "latest" else initial + sum(calls)
    source = (HERE / "Register.lean").read_text() + f"""
namespace Register

theorem observation : {calls}.foldl {update} {initial} = {state} ∧
    {rule} {initial} {calls} = {expected} := by decide
#print axioms observation
"""
    if MATCHES[update] == rule:
        verdict = "proved"
        source += f"theorem verdict : Satisfies {update} {rule} := {update}_{rule}\n"
    elif state != expected:
        verdict = "refuted"
        source += f"""
theorem verdict : ¬ Satisfies {update} {rule} := by
  intro claim
  have mismatch : ({state} : Nat) ≠ {expected} := by decide
  exact mismatch (observation.1.symm.trans ((claim {initial} {calls}).trans observation.2))
"""
    else:
        verdict = "inconclusive"
    if verdict != "inconclusive":
        source += "#print axioms verdict\n"
    return source + "end Register\n", verdict, state, expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--update", choices=MATCHES, required=True)
    parser.add_argument("--rule", choices=MATCHES.values(), required=True)
    parser.add_argument("--initial", type=natural, default=0)
    parser.add_argument("--calls", nargs="*", type=natural, default=[4, 3])
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=False)
    text, status, actual, expected = certificate(args.update, args.rule, args.initial, args.calls)
    proof = args.out / "Register.lean"
    proof.write_text(text)
    proc = subprocess.run(["lean", "--stdin"], cwd=HERE, input=text, text=True, timeout=60,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (args.out / "lean.log").write_text(proc.stdout)
    names = ["observation"] if status == "inconclusive" else ["observation", "verdict"]
    for name in names:
        prefix = f"'Register.{name}' "
        if proc.returncode or not any(prefix + msg in proc.stdout.splitlines() for msg in
                                      ("does not depend on any axioms", "depends on axioms: [propext]")):
            parser.error(f"Lean check failed. See {args.out / 'lean.log'}")
    result = dict(format="srbl-register-model-v1", scope="model", status=status,
                  model="One natural-number register without overflow or host effects",
                  claim="For every initial state and finite call list the update fold equals the specified rule.",
                  update=args.update, rule=args.rule, initial=args.initial, calls=args.calls,
                  observed=actual, expected=expected, proof_sha256=hashlib.sha256(proof.read_bytes()).hexdigest(),
                  theorems=["Register." + name for name in names])
    if status == "inconclusive":
        result["reason"] = "Agreement on this trace alone cannot establish the universal rule."
    (args.out / "report.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps(result))
    return {"proved": 0, "refuted": 1, "inconclusive": 3}[status]


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (OSError, ValueError, subprocess.TimeoutExpired) as exc:
        print(exc, file=sys.stderr)
        sys.exit(2)
