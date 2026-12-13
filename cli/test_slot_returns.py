"""Returned values are part of both the ABI and the audited transition."""
import copy
from pathlib import Path
import tempfile
import unittest

from srbl_core import slot_invariants, slot_model, state_candidates, storage_effects
from srbl_core.execution import CheckError, run
from srbl_core.pipeline import read


ROOT = Path(__file__).resolve().parents[1]
SPEC = ROOT / "tests/storage-invariants/returns.json"
SOURCE = (ROOT / "tests/workflow/slot_returns.rs").read_text()
EFFECTS = storage_effects.extract(SOURCE)


class ReturnTests(unittest.TestCase):
    def test_return_components_and_abi(self):
        row = EFFECTS["endpoints"]["decrease"]
        self.assertEqual(row["result_expressions"], ["lower", "next"])
        self.assertTrue(storage_effects.matches_output(row, [{"tuple": {"value_types": ["u32", "u32"]}}]))
        for output in ([], ["u32", "u32"], [{"tuple": {"value_types": ["u32", "i32"]}}]):
            self.assertFalse(storage_effects.matches_output(row, output))
        explicit = SOURCE.replace("(lower, next)", "return (lower, next,);")
        self.assertEqual(storage_effects.extract(explicit)["endpoints"]["decrease"], row)
        for bad in ("(lower, amount, next)", "(lower, 2u64)", "(lower,)", "unknown"):
            self.assertEqual(storage_effects.extract(SOURCE.replace("(lower, next)", bad))["status"], "blocked")

    def test_abi_inference(self):
        from srbl_core.source_resolution import resolve
        for ty in ("u32", "i128"):
            text = SOURCE.replace("u32", ty)
            abi = dict(name="decrease", inputs=[dict(name="amount", type=ty)],
                       outputs=[{"tuple": {"value_types": [ty, ty]}}])
            ep = dict(name="decrease", abi=abi)
            package = dict(status="discovered", endpoints=[ep], project=dict(source="lib.rs"))
            with tempfile.TemporaryDirectory() as work:
                Path(work, "lib.rs").write_text(text)
                scan = dict(workspace=work, status="completed", packages=dict(p=package))
                methods = resolve(scan)
                drafts = state_candidates.infer(scan, methods, {})
                self.assertTrue(drafts)
                for item in drafts:
                    self.assertEqual(item["predicate"]["result"]["expressions"], ["lower", "next"])
                    self.assertEqual(item["status"], "open")
                abi["outputs"] = []
                self.assertFalse(state_candidates.infer(scan, methods, {}))

    def test_return_last_read(self):
        text = SOURCE.replace("        next\n", "        store.get(&Slot::Upper).unwrap()\n")
        model = slot_model.generate(storage_effects.extract(text))
        self.assertIn("r = t.f_upper", model)
        self.assertIn("r = ((s.f_upper + x_amount))", model)

    def test_selectors(self):
        doc = read(SPEC)
        for bad in ({}, {"missing": [{"pre": "lower"}]}, {"decrease": [{"pre": "lower"}]},
                    {"increase": [{"post": "lower"}]}, {"increase": [{"argument": "missing"}]},
                    {"increase": [{"expression": "r"}]}):
            with self.assertRaises(CheckError):
                slot_invariants.check_effects(dict(doc, returns=bad), EFFECTS)
        source, signatures, names = slot_invariants.compile_invariant(doc, EFFECTS)
        self.assertIn("SlotModel.return_decrease", names)
        self.assertIn("r = (s.f_lower, t.f_lower)", signatures)
        self.assertIn("r = (t.f_upper)", source)
        changed = copy.deepcopy(EFFECTS)
        changed["endpoints"]["decrease"]["result_expressions"] = ["lower"]
        with self.assertRaises(CheckError):
            slot_model.generate(changed)


if __name__ == "__main__":
    class LeanTests(unittest.TestCase):
        def test_independent_specification(self):
            with tempfile.TemporaryDirectory() as work:
                result = slot_invariants.verify(SPEC, Path(work) / "ok", EFFECTS, ROOT)
                self.assertEqual(result["status"], "checked_under_model")
                self.assertIn("SlotModel.return_decrease", result["theorem_types"])
                swapped = storage_effects.extract(SOURCE.replace("(lower, next)", "(next, lower)"))
                with self.assertRaises(CheckError):
                    slot_invariants.verify(SPEC, Path(work) / "wrong", swapped, ROOT)

        def test_signed_tuple_and_overflow(self):
            signed = SOURCE.replace("u32", "i128").replace("u64", "i128")
            model = slot_model.generate(storage_effects.extract(signed))
            model += """
open SlotModel
example : invoke_decrease ⟨0, 0⟩ 2 = some (⟨-2, 0⟩, 0, -2) := rfl
example : invoke_decrease ⟨-170141183460469231731687303715884105728, 0⟩ 1 = none := rfl
#assert_module_standard_axioms
"""
            with tempfile.TemporaryDirectory() as work:
                path = Path(work) / "Signed.lean"
                path.write_text(model)
                run(["lake", "env", "lean", "--root", work, path], ROOT, Path(work) / "signed.log", timeout=90)

    unittest.main()
