"""Portable grammar and scope controls, with a direct Lean integration test."""
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError, run, write_json
from srbl_core.pipeline import read
from srbl_core.slot_invariants import check_effects, compile_invariant, predicate, verify
from srbl_core.storage_effects import extract

ROOT = Path(__file__).resolve().parents[1]
SPEC = ROOT / "tests/storage-invariants/slots.json"
EFFECTS = extract((ROOT / "tests/workflow/slots.rs").read_text())


class InvariantTests(unittest.TestCase):
    def test_partition(self):
        for update in (dict(transitions=["increase"]), dict(initializers=["increase", "__constructor"]),
                       dict(initializers=["increase"], transitions=["__constructor", "decrease"]),
                       dict(state={}), dict(initializers=[])):
            with self.subTest(update=update), self.assertRaises(CheckError):
                check_effects(dict(read(SPEC), **update), EFFECTS)

    def test_linear(self):
        field = {"storage": "lower"}
        formula = {"implies": [{"le": [field, 10]}, {"lt": [{"scale": [2, field]}, 21]}]}
        self.assertEqual(predicate(formula, EFFECTS["fields"]), "((s.f_lower ≤ 10) → ((2 * s.f_lower) < 21))")
        for bad in ({"le": [True, field]}, {"le": [field, field]}, {"lt": [1, 2]},
                    {"ge": [{"storage": "missing"}, 0]}, {"eq": [field, -1]},
                    {"eq": [{"scale": [field, field]}, 1]}, {"lean": "True"}):
            with self.subTest(bad=bad), self.assertRaises(CheckError):
                predicate(bad, EFFECTS["fields"])

    def test_theorems(self):
        source, signatures, names = compile_invariant(read(SPEC), EFFECTS)
        self.assertIn("theorem all_reachable", source)
        self.assertIn("def all_reachable : Prop", signatures)
        self.assertIn("SlotModel.enabled___constructor", names)
        self.assertIn("step_decrease_frame_upper", source)
        self.assertIn("step_increase_frame_lower", source)
        self.assertEqual(len(names), 7)
        self.assertIn("SlotModel.history_preserves", names)
        self.assertIn("SlotModel.attempt_preserves", names)
        self.assertNotIn("call___constructor", source)


if __name__ == "__main__":
    class LeanTests(unittest.TestCase):
        def test_mixed_history(self):
            source, _, _ = compile_invariant(read(SPEC), EFFECTS)
            examples = """
open SlotModel
def requests : List Request :=
  [.call_decrease 2, .call_decrease 9, .call_increase 5,
   .call_increase 18446744073709551615, .call_decrease 3]
example : requests.foldl attempt ⟨10, 20⟩ = ⟨5, 25⟩ := by simp [requests, attempt, step_decrease, step_increase]
example : Policy (requests.foldl attempt ⟨10, 20⟩) :=
  history_preserves _ (by unfold Policy; decide) _
#assert_module_standard_axioms
"""
            with tempfile.TemporaryDirectory() as work:
                src = Path(work) / "Mixed.lean"
                src.write_text(source + examples)
                run(["lake", "env", "lean", "--root", work, src], ROOT,
                    Path(work) / "mixed.log", timeout=90)

        def test_checked_negation(self):
            with tempfile.TemporaryDirectory() as work:
                positive = verify(SPEC, Path(work) / "ok", EFFECTS, ROOT)
                self.assertEqual(positive["status"], "checked_under_model")
                self.assertEqual(len(positive["theorem_types"]), 12)
                doc = read(SPEC)
                doc["predicate"]["and"][1]["le"][0]["add"][1] = 11
                path = Path(work) / "false.json"
                write_json(path, doc)
                negative = verify(path, Path(work) / "bad", EFFECTS, ROOT)
                self.assertEqual(negative["status"], "refuted_under_model")
                self.assertIn("SlotModel.refuted", negative["theorem_types"])
                self.assertNotIn("SlotModel.all_reachable", negative["theorem_types"])
    unittest.main()
