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
SOURCE = """import Aeneas
open Aeneas Aeneas.Std Result
def Sample.rest (x y : Nat) := if x < y then y - x else 0
def Sample.total (x y : Nat) := x + y
def Sample.gap (x y : Nat) := x + y
def Sample.square (x y : Nat) := (x + y) * (x + y)
def Sample.cap (x y : Std.U32) : Result Std.U32 := if x < y then ok x else ok y
def Sample.credit (x y k : Nat) := (x - k) + (y + k)
def Sample.fraction (x y : Nat) := x / y * y + x % y
def Sample.partition (x y : Nat) := min x y + max x y
def Sample.add (x y : Std.U32) : Result Std.U32 := x + y
"""
# Signature, diagnostic goal, first expected strategy.
CASES = {
    "rest": ("∀ x y : Nat, Sample.rest x y = y - x", "⊢ if x < y then y - x else 0 = y - x", "finish_cases"),
    "total": ("∀ x y : Nat, Sample.total x y = x + y ∧ Sample.total x y ≥ x", "", "finish_conjunctions"),
    "gap": ("∀ x y : Nat, ∃ d : Nat, d + x = Sample.gap x y", "", "lemma_gap"),
    "square": ("∀ x y : Nat, Sample.square x y = x * x + 2 * x * y + y * y", "", "lemma_expansion"),
    "credit": ("∀ x y k : Nat, k ≤ x → Sample.credit x y k = x + y", "", "lemma_balance"),
    "fraction": ("∀ x y : Nat, Sample.fraction x y = x", "⊢ x / y * y + x % y = x", "lemma_quotient"),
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
                (lean / "EndpointScan").mkdir(parents=True)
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
                # Rebuild the branch-sensitive proof alone in a fresh project.
                name = "Search.cap"
                path.write_text(HEADER + f"def {name} : Prop := {CASES['cap'][0]}\n")
                frozen = {name: expected[name]}

                def check(text):
                    proof.write_text(text + "\n" + theorem_commands([name], True)
                                     + "\n#assert_module_standard_axioms\n")
                    run(["lake", "env", "lean", PROOF_FILE], lean, log, timeout=120)

                result = repair(lean, out, {"theorem": name}, path, frozen, "Sample.cap",
                                None, check, attempts=1, local=True)
                self.assertEqual(result["status"], "candidate_checked")
                self.assertIn("lemma_square", result["winning_proposal"]["steps"])
                replay(lean, home, out / "replay", name, frozen)

    unittest.main()
