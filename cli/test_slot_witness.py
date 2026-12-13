"""Checked model witnesses for a call enabled by a different endpoint."""
from pathlib import Path
import tempfile
import unittest

from srbl_core import slot_invariants, slot_witness, storage_effects
from srbl_core.execution import write_json

ROOT = Path(__file__).resolve().parents[1]
SOURCE = """
impl Steps {
    pub fn init(e: Env) {
        let s = e.storage().persistent();
        s.set(&Key::Units, &0u32);
    }
    pub fn add(e: Env, qty: u32) {
        let s = e.storage().persistent();
        let x: u32 = s.get(&Key::Units).unwrap();
        s.set(&Key::Units, &(x + qty));
    }
    pub fn take(e: Env) -> u32 {
        let s = e.storage().persistent();
        let x: u32 = s.get(&Key::Units).unwrap();
        let y = x.checked_sub(1u32).unwrap();
        s.set(&Key::Units, &y);
        y
    }
}
"""
DOC = dict(format="srbl-slots-v1", id="steps",
           state={"units": dict(storage="persistent", type="u32")},
           predicate={"ge": [{"storage": "units"}, 0]},
           initializers=["init"], transitions=["take", "add"],
           returns={"take": [{"post": "units"}]})


class Search(unittest.TestCase):
    def test_composed_call(self):
        effects = storage_effects.extract(SOURCE)
        path = next(p for p in slot_witness.candidates(DOC, effects, "take") if len(p) == 3)
        expr = slot_witness.expression(path, effects)
        self.assertIn("step_init", expr)
        self.assertIn("step_add s 1", expr)
        self.assertIn("invoke_take s", expr)
        self.assertEqual(expr.count(".bind"), 2)


if __name__ == "__main__":
    class Replay(unittest.TestCase):
        def test_mixed_and_no_match(self):
            for amount in (1, 2):
                with self.subTest(amount=amount), tempfile.TemporaryDirectory() as work:
                    doc = Path(work) / "spec.json"
                    write_json(doc, DOC)
                    effects = storage_effects.extract(SOURCE.replace("1u32", str(amount) + "u32"))
                    proof = slot_invariants.verify(doc, Path(work) / "checked", effects, ROOT)
                    check = proof["successful_calls"]["take"]
                    if amount == 1:
                        self.assertEqual([s["endpoint"] for s in check["trace"]], ["init", "add", "take"])
                        self.assertIn(check["theorem"], proof["theorem_types"])
                    else:
                        # Two additions would enable take. A bounded miss stays open.
                        self.assertEqual(check["status"], "open")
                        self.assertNotIn("SlotModel.success_take", proof["theorem_types"])
    unittest.main()
