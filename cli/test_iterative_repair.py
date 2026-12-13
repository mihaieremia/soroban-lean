"""Portable controls and a direct Lean trial with a deliberately redundant tactic."""
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import Mock, patch

from srbl_core.execution import CheckError, run
from srbl_core.lean import PROOF_FILE, signature_hashes, theorem_commands
from srbl_core.proof_repair import repair
from srbl_core.repair_guidance import diagnosis, edits
from srbl_core.source_replay import prepare, replay

NAME = "Example.swap"
ROOT = "Example.total"
SIG = """import EndpointScan
import SorobanLean.ProofAudit
def Example.swap : Prop :=
  ∀ x y : Nat, Example.total x y = y + x
"""


class IterationTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)
        self.path = self.folder / "Signatures.lean"
        self.path.write_text(SIG)
        self.lean = self.folder / "lean"
        code = self.lean / "EndpointScan"
        code.mkdir(parents=True)
        (code / "Funs.lean").write_text("import Aeneas\ndef Example.total (x y : Nat) := x + y\n")
        self.expected = {NAME: "1" * 64}

    def attempt(self, check, provider=None, **options):
        return repair(self.lean, self.folder, {"theorem": NAME}, self.path,
                      self.expected, ROOT, provider, check, local=True, **options)

    def test_edit_goal(self):
        issue = diagnosis("error: unsolved goals\n⊢ n * n = n ^ 2")
        self.assertEqual(edits({"steps": ["intros"]}, issue), [{"steps": ["intros", "ring"]}])
        self.assertEqual(edits({"steps": ["rw h"]}, diagnosis("rewrite failed")), [{"steps": ["rw_back h"]}])
        self.assertEqual(edits({"steps": ["rfl"]}, diagnosis("type mismatch")), [])

    def test_repeated_drafts_do_not_reinvoke_lean(self):
        router = Mock()
        router.request.return_value = {"steps": ["rfl"]}
        check = Mock(side_effect=CheckError("open"))
        with patch("srbl_core.proof_repair.local_proposals", return_value=[router.request.return_value]):
            with self.assertRaisesRegex(CheckError, "exhausted"):
                self.attempt(check, router, attempts=2)
        check.assert_called_once()
        receipt = json.loads((self.folder / "proof-repair/attempts.json").read_text())
        self.assertEqual([x["origin"] for x in receipt["attempts"]], ["local", "provider", "provider"])
        self.assertIn("duplicate", receipt["attempts"][-1]["diagnostic"])
        self.assertNotIn("winning_proposal", receipt)

    def test_knowledge_diagnostics_remain_local(self):
        def reject(_):
            (self.folder / "proof.log").write_text("private-identifier")
            raise CheckError("open")
        router = Mock()
        router.request.return_value = {"steps": ["rfl"]}
        prior = [{"id": "test", "proposal": {"steps": ["intro private_name"]}}]
        with patch("srbl_core.proof_repair.local_proposals", return_value=[]):
            with self.assertRaisesRegex(CheckError, "exhausted"):
                self.attempt(reject, router, attempts=1, strategies=prior)
        packet = router.request.call_args.args[1]
        self.assertNotIn("private", json.dumps(packet))
        self.assertIsNone(packet["previous"])

    def test_reject_mutated_model(self):
        def changed(_):
            (self.lean / "EndpointScan/Funs.lean").write_text("def changed := True")
            raise CheckError("open")
        with self.assertRaisesRegex(CheckError, "inputs changed"):
            self.attempt(changed, attempts=2)


if __name__ == "__main__":
    class OfflineLeanTests(IterationTests):
        def test_adaptive_replay(self):
            library = Path(os.environ.get("SRBL_HOME", Path(__file__).resolve().parents[1]))
            prepare(self.lean, library)
            run(["lake", "build", "EndpointScan"], self.lean, self.folder / "build.log", timeout=600)
            self.expected = signature_hashes(self.path, [NAME], self.lean, self.folder)

            def check(text):
                audit = "\n" + theorem_commands([NAME], True) + "\n#assert_module_standard_axioms\n"
                (self.lean / PROOF_FILE).write_text(text + audit)
                run(["lake", "env", "lean", PROOF_FILE], self.lean, self.folder / "proof.log", timeout=120)

            initial = ["intros", "unfold_root", "omega", "rfl"]
            with patch("srbl_core.proof_repair.local_proposals", return_value=[{"steps": initial}]):
                record = self.attempt(check, attempts=2)
            self.assertEqual(record["attempts"][1]["issue"], "finished")
            self.assertEqual(record["winning_proposal"]["steps"], initial[:-1])
            replay(self.lean, library, self.folder / "replay", NAME, self.expected)

    unittest.main()
