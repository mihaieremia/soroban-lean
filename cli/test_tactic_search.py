"""Portable search controls. Run this file directly for the offline Lean audit."""
import os
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError, run
from srbl_core.lean import PROOF_FILE, compare_statements, signature_hashes, theorem_commands
from srbl_core.proof_repair import local_proposals, render, repair
from srbl_core.source_replay import prepare, replay

HEADER = """import EndpointScan
import SorobanLean.ProofAudit
open Aeneas Aeneas.Std Result
"""
HELPER = """import Aeneas
open Aeneas Aeneas.Std Result
def Sample.round (x y : Nat) := x / y
"""
SOURCE = """import EndpointScan.Helpers.Funs
open Aeneas Aeneas.Std Result
def Sample.rest (x y : Nat) := if x < y then y - x else 0
def Sample.total (x y : Nat) := x + y
def Sample.gap (x y : Nat) := x + y
def Sample.square (x y : Nat) := (x + y) * (x + y)
def Sample.cap (x y : Std.U32) : Result Std.U32 := if x < y then ok x else ok y
def Sample.credit (x y k : Nat) := (x - k) + (y + k)
def Sample.fraction (x y : Nat) := x / y * y + x % y
def Sample.quote (x y : Std.U32) : Result Nat := ok (Sample.round x.val y.val)
def Sample.partition (x y : Nat) := min x y + max x y
def Sample.product (x y : Std.U32) : Result Std.U32 := x * y
def Sample.subtract (x y : Std.U32) : Result Std.U32 := x - y
def Sample.left (x y : Std.U32) : Result Std.U32 := x <<< y
def Sample.right (x y : Std.U32) : Result Std.U32 := x >>> y
def Sample.sum (x y : Std.U32) : Result Std.U32 := x + y
def Sample.divide_ok (x y : Std.U32) : Result Std.U32 := x / y
def Sample.modulo_ok (x y : Std.U32) : Result Std.U32 := x % y
def Sample.divide (x y : Std.U32) : Result Std.U32 := x / y
def Sample.modulo (x y : Std.U32) : Result Std.U32 := x % y
def Sample.add (x y : Std.U32) : Result Std.U32 := x + y
"""
# Signature, diagnostic goal, first expected strategy.
CASES = {
    "divide_ok": ("∀ x y : Std.U32, (y.val : Int) ≠ 0 → Sample.divide_ok x y ⦃ r => "
                  "(r.val : Int) = (x.val : Int) / (y.val : Int) ⦄", "", "guarded_division"),
    "modulo_ok": ("∀ x y : Std.U32, (y.val : Int) > 0 → Sample.modulo_ok x y ⦃ r => "
                  "(r.val : Int) = (x.val : Int) % (y.val : Int) ∧ (r.val : Int) < (y.val : Int) ⦄",
                  "", "guarded_division"),
    **{op: (f"∀ x y : Std.U32, {cond} → Sample.{op} x y = Result.fail .integerOverflow",
             "", "u32_overflow") for op, cond in (
        ("sum", "(x.val : Int) + y.val > 4294967295"),
        ("product", "(x.val : Int) * y.val > 4294967295"),
        ("subtract", "(x.val : Int) < y.val"),
        ("left", "(y.val : Int) ≥ 32"),
        ("right", "(y.val : Int) ≥ 32"))},
    "divide": ("∀ x y : Std.U32, (y.val : Int) = 0 → Sample.divide x y = Result.fail .divisionByZero",
               "", "zero_divisor"),
    "modulo": ("∀ x y : Std.U32, (y.val : Int) = 0 → Sample.modulo x y = Result.fail .divisionByZero",
               "", "zero_divisor"),
    "rest": ("∀ x y : Nat, Sample.rest x y = y - x", "⊢ if x < y then y - x else 0 = y - x", "finish_cases"),
    "total": ("∀ x y : Nat, Sample.total x y = x + y ∧ Sample.total x y ≥ x", "", "finish_conjunctions"),
    "gap": ("∀ x y : Nat, ∃ d : Nat, d + x = Sample.gap x y", "", "lemma_gap"),
    "square": ("∀ x y : Nat, Sample.square x y = x * x + 2 * x * y + y * y", "", "lemma_expansion"),
    "credit": ("∀ x y k : Nat, k ≤ x → Sample.credit x y k = x + y", "", "lemma_balance"),
    "fraction": ("∀ x y : Nat, Sample.fraction x y = x", "⊢ x / y * y + x % y = x", "lemma_quotient"),
    "quote": ("∀ x y : Std.U32, y.val ≠ 0 → Sample.quote x y ⦃ r => r * y.val ≤ x.val ∧ "
              "x.val < (r + 1) * y.val ∧ r * y.val + x.val % y.val = x.val ∧ "
              "x.val % y.val < y.val ⦄", "", "finish_division"),
    "round": ("∀ x y : Nat, 0 < y → y * Sample.round x y ≤ x ∧ x < y * (Sample.round x y + 1)",
              "⊢ y * (x / y) ≤ x", "finish_division"),
    "partition": ("∀ x y : Nat, Sample.partition x y = x + y", "⊢ min x y + max x y = x + y", "lemma_partition"),
    "cap": ("∀ x y : Std.U32, Sample.cap x y ⦃ r => ∃ k : Nat, k + 2 * r.val + 1 = "
            "(r.val + 1) * (r.val + 1) ∧ r.val = min x.val y.val ⦄", "", "lemma_square"),
    "add": ("∀ x y : Std.U32, x.val + y.val ≤ Std.U32.max → "
            "Sample.add x y ⦃ r => r.val = x.val + y.val ⦄", "", "reduce_result"),
}


class SearchTests(unittest.TestCase):
    def test_select_and_render(self):
        for root, (claim, diagnostic, strategy) in CASES.items():
            with self.subTest(root=root):
                choices = local_proposals(claim, diagnostic)
                self.assertIn(strategy, choices[0]["steps"])
                self.assertLessEqual(len(choices), 8)
                self.assertEqual(len(set(render(p, "Sample." + root) for p in choices)), len(choices))

    def test_diagnostics_do_not_emit_text(self):
        claim = "∀ x : Nat, Sample.credit x = x"
        proposals = local_proposals(claim, "⊢ x / y * y + x % y = x\n#eval user_payload")
        self.assertIn("lemma_quotient", proposals[0]["steps"])
        for proposal in proposals:
            self.assertNotIn("user_payload", render(proposal, "Sample.credit"))
        self.assertNotIn("lemma_quotient", local_proposals(claim, "⊢ x % y / y" + " " * 4000)[0]["steps"])

    def test_helper_bounds(self):
        for steps in (["lemma_balance"] * 2, ["lemma_square\nrun_tac"],
                      ["lemma_square", "lemma_expansion", "lemma_balance", "lemma_quotient", "lemma_partition"],
                      ["lemma_square", dict(have="srbl_lemma_square", claim={"eq": [0, 0]}, proof=["rfl"])]):
            with self.assertRaises(CheckError):
                render({"steps": steps}, "Sample.credit")


if __name__ == "__main__":
    class OfflineTests(unittest.TestCase):
        def test_audit_and_replay(self):
            home = Path(os.environ.get("SRBL_HOME", Path(__file__).resolve().parents[1]))
            with tempfile.TemporaryDirectory() as work:
                out = Path(work)
                lean = out / "lean"
                (lean / "EndpointScan/Helpers").mkdir(parents=True)
                (lean / "EndpointScan/Helpers/Funs.lean").write_text(HELPER)
                (lean / "EndpointScan/Funs.lean").write_text(SOURCE)
                prepare(lean, home)
                run(["lake", "build", "EndpointScan"], lean, out / "build.log", timeout=600)
                names, signatures, proofs = [], [HEADER], {}
                for root, (claim, goal, _) in CASES.items():
                    name = "Search." + root
                    names.append(name)
                    signature = f"def {name} : Prop := {claim}\n"
                    signatures.append(signature)
                    body = render(local_proposals(signature, goal)[0], "Sample." + root)
                    proofs[name] = f"theorem {name} : {claim} := by\n{body}\n"
                path = out / "Signatures.lean"
                path.write_text("".join(signatures))
                expected = signature_hashes(path, names, lean, out)
                proof = lean / PROOF_FILE
                proof.write_text(HEADER + "".join(proofs.values()) + theorem_commands(names, True)
                                 + "\n#assert_module_standard_axioms\n")
                log = out / "proof.log"
                run(["lake", "env", "lean", PROOF_FILE], lean, log, timeout=120)
                compare_statements(log, names, expected)
                # Strict rounding bounds fail at a zero divisor. The search
                # tactic must leave that obligation open when the premise is absent.
                false_claim = CASES["quote"][0].replace("y.val ≠ 0 → ", "")
                body = render(local_proposals(false_claim)[0], "Sample.quote")
                proof.write_text(HEADER + f"theorem Search.bad : {false_claim} := by\n{body}\n")
                with self.assertRaises(CheckError):
                    run(["lake", "env", "lean", PROOF_FILE], lean, log, timeout=120)
                self.assertIn("error:", log.read_text())
                # The exact upper bound is representable. Neither summing to
                # U32.max nor a shift by 31 is sufficient for a trap.
                for root, old, new in (("sum", "> 4294967295", "≥ 4294967295"),
                                       ("left", "≥ 32", "≥ 31")):
                    bad = CASES[root][0].replace(old, new)
                    self.assertNotEqual(bad, CASES[root][0])
                    body = render(local_proposals(bad)[0], "Sample." + root)
                    proof.write_text(HEADER + f"theorem Search.boundary : {bad} := by\n{body}\n")
                    with self.assertRaises(CheckError):
                        run(["lake", "env", "lean", PROOF_FILE], lean, log, timeout=120)
                    self.assertIn("error:", log.read_text())
                # Independently replay both a branch-sensitive theorem and
                # the rounding theorem which calls a nested helper module.
                for root in ("cap", "quote"):
                    name = "Search." + root
                    folder = out / root
                    folder.mkdir()
                    path.write_text(HEADER + f"def {name} : Prop := {CASES[root][0]}\n")
                    frozen = {name: expected[name]}

                    def check(text):
                        proof.write_text(text + "\n" + theorem_commands([name], True)
                                         + "\n#assert_module_standard_axioms\n")
                        run(["lake", "env", "lean", PROOF_FILE], lean, folder / "proof.log", timeout=120)

                    result = repair(lean, folder, {"theorem": name}, path, frozen, "Sample." + root,
                                    None, check, attempts=1, local=True)
                    self.assertEqual(result["status"], "candidate_checked")
                    self.assertIn(CASES[root][2], result["winning_proposal"]["steps"])
                    replay(lean, home, folder / "replay", name, frozen)

    unittest.main()
