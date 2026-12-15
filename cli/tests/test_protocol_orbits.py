"""Weighted balances with a periodically reversing remainder."""
import tempfile
import unittest
from pathlib import Path
from srbl_core import protocol_orbits, slot_invariants, storage_effects
from srbl_core.execution import CheckError, write_json
from test_protocol_spreads import infer, ROOT

SOURCE = """
impl Synthetic {
 pub fn new(e: Env, start: i64) {
   let s = e.storage().persistent();
   s.set(&Key::Left, &(start + start));
   s.set(&Key::Right, &start);
 }
 pub fn deposit(e: Env, n: i64) -> i64 {
   let s = e.storage().persistent();
   let a: i64 = s.get(&Key::Left).unwrap();
   let b: i64 = s.get(&Key::Right).unwrap();
   let twice = n + n;
   let next = a + twice;
   s.set(&Key::Left, &next);
   s.set(&Key::Right, &(b + n));
   next
 }
 pub fn settle(e: Env) -> i64 {
   let s = e.storage().persistent();
   let a: i64 = s.get(&Key::Left).unwrap();
   let b: i64 = s.get(&Key::Right).unwrap();
   let twice = b + b;
   let delta = a - twice;
   let fee = twice - delta;
   let next = fee + 1;
   s.set(&Key::Left, &next);
   next
 }
}
"""


class Weighted(unittest.TestCase):
    def test_reflection(self):
        for source in (SOURCE, SOURCE.replace("i64", "u64")):
            spec = protocol_orbits.infer(storage_effects.extract(source))
            lhs = {"storage": "left"}
            rhs = {"scale": [2, {"storage": "right"}]}
            self.assertEqual(spec["predicate"], {"and": [
                {"le": [rhs, lhs]}, {"le": [lhs, {"add": [rhs, 1]}]}]})
            self.assertEqual(infer(source)[0]["predicate"], spec["predicate"])

    def test_drift_rejected(self):
        for source in (SOURCE.replace("twice - delta", "twice + delta"),
                       SOURCE.replace("a + twice", "a + n")):
            with self.assertRaises(CheckError):
                protocol_orbits.infer(storage_effects.extract(source))


if __name__ == "__main__":
    class Replay(unittest.TestCase):
        def test_history(self):
            with tempfile.TemporaryDirectory() as work:
                doc = infer(SOURCE)[0]["stateful"]["specification"]
                path = Path(work) / "inferred.json"
                write_json(path, doc)
                result = slot_invariants.verify(path, Path(work) / "proof", storage_effects.extract(SOURCE), ROOT)
                self.assertEqual(result["status"], "checked_under_model")
                self.assertIn("SlotModel.history_preserves", result["theorem_types"])
                self.assertEqual(result["correspondence"], "open")
    unittest.main()
