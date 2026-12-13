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


RETURN_SPEC = ROOT / "tests/storage-invariants/returns.json"
RETURN_EFFECTS = extract((ROOT / "tests/workflow/slot_returns.rs").read_text())
POST = {
    "__constructor": {"eq": [{"post": "lower"}, 10]},
    "decrease": {"and": [
        {"eq": [{"add": [{"result": 1}, {"argument": "amount"}]}, {"result": 0}]},
        {"lt": [{"result": 1}, {"post": "upper"}]},
    ]},
    "increase": {"gt": [{"result": 0}, {"pre": "lower"}]},
}


class InvariantTests(unittest.TestCase):
    def test_postconditions(self):
        spec = dict(read(RETURN_SPEC), postconditions=POST)
        source, signatures, names = compile_invariant(spec, RETURN_EFFECTS)
        self.assertIn("SlotModel.post___constructor", names)
        self.assertIn("SlotModel.history_call_decrease", names)
        self.assertIn("SlotModel.history_rollback_decrease", names)
        self.assertIn("invoke_decrease s x_amount = none → attempt s (.call_decrease x_amount) = s", signatures)
        self.assertNotIn("SlotModel.history_call___constructor", names)
        self.assertIn("attempt s (.call_decrease x_amount) = t ∧ Policy t", signatures)
        self.assertIn("(r.2 + x_amount) = r.1", signatures)
        self.assertIn("invoke_decrease_project, h", source)
        for operand in ({"result": -1}, {"result": 2}, {"result": False}, {"storage": "lower"},
                        {"pre": "absent"}, {"post": "absent"}, {"argument": "unknown"}):
            with self.subTest(operand=operand), self.assertRaises(CheckError):
                check_effects(dict(spec, postconditions={"decrease": {"eq": [operand, 1]}}), RETURN_EFFECTS)
        for invalid in ({}, {"other": POST["increase"]}, {"__constructor": POST["increase"]}):
            with self.assertRaises(CheckError):
                check_effects(dict(spec, postconditions=invalid), RETURN_EFFECTS)
        with self.assertRaises(CheckError):
            check_effects(dict(spec, predicate=POST["increase"]), RETURN_EFFECTS)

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
        self.assertEqual(len(names), 12)
        self.assertIn("SlotModel.history_net_lower", names)
        self.assertIn("SlotModel.history_net_upper", names)
        self.assertIn("SlotModel.history_preserves", names)
        self.assertIn("SlotModel.attempt_preserves", names)
        self.assertNotIn("call___constructor", source)


if __name__ == "__main__":
    class LeanTests(unittest.TestCase):
        def test_observed_postconditions(self):
            with tempfile.TemporaryDirectory() as work:
                spec = Path(work) / "post.json"
                doc = dict(read(RETURN_SPEC), postconditions=POST)
                write_json(spec, doc)
                result = verify(spec, Path(work) / "checked", RETURN_EFFECTS, ROOT)
                self.assertEqual(result["status"], "checked_under_model")
                self.assertEqual(result["postconditions"], POST)
                self.assertIn("SlotModel.history_call_increase", result["theorem_types"])
                # This strengthening fails on a successful zero-amount call.
                write_json(spec, dict(doc, postconditions={
                    "increase": {"gt": [{"result": 0}, {"pre": "upper"}]}}))
                with self.assertRaises(CheckError):
                    verify(spec, Path(work) / "false", RETURN_EFFECTS, ROOT)

        def test_no_return_postconditions(self):
            with tempfile.TemporaryDirectory() as work:
                spec = Path(work) / "post.json"
                post = {"decrease": {"eq": [{"add": [{"post": "lower"}, {"argument": "amount"}]},
                                            {"pre": "lower"}]}}
                write_json(spec, dict(read(SPEC), postconditions=post))
                result = verify(spec, Path(work) / "checked", EFFECTS, ROOT)
                self.assertEqual(result["status"], "checked_under_model")
                self.assertIn("SlotModel.history_call_decrease", result["theorem_types"])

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
                self.assertEqual(len(positive["theorem_types"]), 19)
                for method in ("increase", "decrease"):
                    witness = positive["successful_calls"][method]
                    self.assertIn(witness["theorem"], positive["theorem_types"])
                    self.assertEqual(witness["trace"][-1]["arguments"], {"amount": 1})
                doc = read(SPEC)
                doc["predicate"]["and"][1]["le"][0]["add"][1] = 11
                path = Path(work) / "false.json"
                write_json(path, doc)
                negative = verify(path, Path(work) / "bad", EFFECTS, ROOT)
                self.assertEqual(negative["status"], "refuted_under_model")
                self.assertIn("SlotModel.refuted", negative["theorem_types"])
                self.assertNotIn("SlotModel.all_reachable", negative["theorem_types"])
    unittest.main()
