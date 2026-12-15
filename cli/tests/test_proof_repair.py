"""Portable controls plus direct offline Lean proof and clean replay."""
import json
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError, run
from srbl_core.lean import PROOF_FILE, compare_statements, signature_hashes, theorem_commands
from srbl_core.proof_repair import render, repair
from srbl_core.source_replay import prepare, replay

ROOT = Path(__file__).resolve().parents[2]
NAME = "Square.spec"
METHOD = "Sample.square"
PROP = {"theorem": NAME}
SIGNATURE = """import EndpointScan
import SorobanLean.ProofAudit

def Square.spec : Prop :=
  ∀ x y : Nat, Sample.square x y = x * x + 2 * x * y + y * y
"""
CLAIM = {"eq": [
    {"mul": [{"add": ["x", "y"]}, {"add": ["x", "y"]}]},
    {"add": [{"add": [{"mul": ["x", "x"]}, {"mul": [{"mul": [2, "x"]}, "y"]}]},
             {"mul": ["y", "y"]}]},
]}
PROPOSAL = {"steps": ["intro x y", "unfold_root",
                      {"have": "square", "claim": CLAIM, "proof": ["ring"]},
                      "exact square"]}


class Recorded:
    def __init__(self, *responses):
        self.packets = []
        self.responses = iter(responses)

    def request(self, stage, packet):
        if stage != "proof":
            raise ValueError(stage)
        self.packets.append(packet)
        return next(self.responses)


def setup(work):
    folder = Path(work)
    lean = folder / "lean"
    source = lean / "EndpointScan"
    source.mkdir(parents=True)
    (source / "Funs.lean").write_text(
        "import Aeneas\ndef Sample.square (x y : Nat) := (x + y) * (x + y)\n")
    path = folder / "Signatures.lean"
    path.write_text(SIGNATURE)
    return lean, folder, path


class ProposalTests(unittest.TestCase):
    def test_scoped_helper(self):
        text = render(PROPOSAL, METHOD)
        self.assertIn("unfold «Sample».«square»", text)
        self.assertIn("have «square»", text)
        self.assertTrue(text.endswith("    ring\n  exact «square»\n"))

    def test_witness(self):
        text = render({"steps": [{"witness": {"mul": ["r.val", "r.val"]}}, "ring"]}, METHOD)
        self.assertIn("refine ⟨(«r».«val» * «r».«val»), ?_⟩", text)
        for invalid in ("by sorry", -1, 2**128, {"mul": ["x", "by run_tac"]}, {"eq": [0, 0]}):
            with self.subTest(witness=invalid), self.assertRaises(CheckError):
                render({"steps": [{"witness": invalid}]}, METHOD)

    def test_invalid_steps(self):
        for step in ("admit", "axiom post : False", "exact sorryAx", "rfl\n#eval 1",
                     "exact x --", "intro x.y", "rw ", "rw [h]", "apply h;", True,
                     dict(have="h", claim=CLAIM, proof=["sorry"]),
                     dict(have="h", claim={"eq": [True, 1]}, proof=["omega"]),
                     dict(have="h", claim={"eq": ["x\nrfl", 1]}, proof=["omega"]),
                     dict(have="h", claim={"eq": ["x", "y"]}, proof=[])):
            with self.subTest(step=step), self.assertRaises(CheckError):
                render({"steps": [step]}, METHOD)
        for response in ({"steps": ["rfl"], "statement": "True"}, {"steps": ["rfl"] * 33},
                         {"steps": []}, {}, None):
            with self.subTest(response=response), self.assertRaises(CheckError):
                render(response, METHOD)

    def test_exhaustion_and_feedback(self):
        with tempfile.TemporaryDirectory() as work:
            lean, folder, path = setup(work)
            router = Recorded({"steps": ["sorry"]}, {"steps": ["rfl"]})

            def reject(text):
                (folder / "proof.log").write_text("/tmp/local/test.lean:5:4: error: unsolved goals")
                raise CheckError("unsolved")

            with self.assertRaisesRegex(CheckError, "exhausted"):
                repair(lean, folder, PROP, path, {NAME: "0" * 64}, METHOD, router, reject, attempts=2)
            result = json.loads((folder / "proof-repair/attempts.json").read_text())
            self.assertEqual(len(result["attempts"]), 2)
            self.assertEqual(router.packets[-1]["diagnostics"], "unsupported tactic")
            self.assertIn("unsolved goals", result["attempts"][-1]["diagnostic"])
            self.assertNotIn("/tmp/", result["attempts"][-1]["diagnostic"])
            self.assertEqual(result["status"], "open")
            self.assertEqual(path.read_text(), SIGNATURE)

    def test_frozen_inputs(self):
        for target in ("Signatures.lean", "lean/EndpointScan/Funs.lean"):
            with self.subTest(target=target), tempfile.TemporaryDirectory() as work:
                lean, folder, path = setup(work)

                def changed(text):
                    (folder / target).write_text("def Replacement := True")

                with self.assertRaisesRegex(CheckError, "inputs changed"):
                    repair(lean, folder, PROP, path, {NAME: "0" * 64}, METHOD, Recorded(PROPOSAL), changed)

    def test_changed_type_never_accepted(self):
        with tempfile.TemporaryDirectory() as work:
            lean, folder, path = setup(work)

            def changed(text):
                (lean / PROOF_FILE).write_text(text + "\n" + theorem_commands([NAME], True)
                                               + "\n#assert_module_standard_axioms\n")
                row = json.dumps(dict(name=NAME, type="True"))
                (folder / "proof.log").write_text("SRBL_THEOREM_TYPE " + row)

            with self.assertRaisesRegex(CheckError, "type changed"):
                repair(lean, folder, PROP, path, {NAME: "0" * 64}, METHOD, Recorded(PROPOSAL), changed)


if __name__ == "__main__":
    class OfflineLeanTests(unittest.TestCase):
        def test_helper_after_failure(self):
            with tempfile.TemporaryDirectory() as work:
                lean, folder, path = setup(work)
                prepare(lean, ROOT)
                run(["lake", "build", "EndpointScan"], lean, folder / "build.log", timeout=600)
                expected = signature_hashes(path, [NAME], lean, folder)

                def check(text):
                    (lean / PROOF_FILE).write_text(text + "\n" + theorem_commands([NAME], True)
                                                   + "\n#assert_module_standard_axioms\n")
                    log = folder / "proof.log"
                    run(["lake", "env", "lean", PROOF_FILE], lean, log, timeout=120)
                    compare_statements(log, [NAME], expected)

                router = Recorded({"steps": ["rfl"]}, PROPOSAL)
                summary = repair(lean, folder, PROP, path, expected, METHOD, router, check, attempts=2)
                self.assertEqual(summary["status"], "candidate_checked")
                self.assertIn("error", router.packets[1]["diagnostics"])
                self.assertEqual(router.packets[0]["frozen"], router.packets[1]["frozen"])
                replay(lean, ROOT, folder / "replay", NAME, expected)

    unittest.main()
