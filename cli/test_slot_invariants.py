"""Portable grammar and scope controls, with a direct Lean integration test."""
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError, write_json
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
        self.assertEqual(len(names), 5)


if __name__ == "__main__":
    class LeanTests(unittest.TestCase):
        def test_checked_negation(self):
            with tempfile.TemporaryDirectory() as work:
                positive = verify(SPEC, Path(work) / "ok", EFFECTS, ROOT)
                self.assertEqual(positive["status"], "checked_under_model")
                self.assertEqual(len(positive["theorem_types"]), 10)
                doc = read(SPEC)
                doc["predicate"]["and"][1]["le"][0]["add"][1] = 11
                path = Path(work) / "false.json"
                write_json(path, doc)
                negative = verify(path, Path(work) / "bad", EFFECTS, ROOT)
                self.assertEqual(negative["status"], "refuted_under_model")
                self.assertIn("SlotModel.refuted", negative["theorem_types"])
                self.assertNotIn("SlotModel.all_reachable", negative["theorem_types"])
    unittest.main()
