"""Non-monotone accounting differences across synthetic protocol endpoints."""
from pathlib import Path
import tempfile
import unittest

from srbl_core import protocol_accounting, protocol_spreads, slot_invariants, storage_effects
from srbl_core.execution import CheckError, write_json

ROOT = Path(__file__).resolve().parents[2]
SOURCE = """
impl Synthetic {
 pub fn new(e: Env, start: u64) {
   let s = e.storage().persistent();
   s.set(&Key::Left, &start);
   s.set(&Key::Right, &(start + 7));
 }
 pub fn deposit(e: Env, n: u64) -> (u64, u64) {
   let s = e.storage().persistent();
   let a: u64 = s.get(&Key::Left).unwrap();
   let b: u64 = s.get(&Key::Right).unwrap();
   s.set(&Key::Left, &(a + n));
   s.set(&Key::Right, &(b + n));
   (s.get(&Key::Left).unwrap(), s.get(&Key::Right).unwrap())
 }
 pub fn settle(e: Env, n: u64) -> u64 {
   let s = e.storage().persistent();
   let a: u64 = s.get(&Key::Left).unwrap();
   let b: u64 = s.get(&Key::Right).unwrap();
   let debit = b.checked_sub(n).unwrap();
   let fee = debit + 1;
   let first = a.checked_sub(n).unwrap();
   s.set(&Key::Left, &fee);
   s.set(&Key::Right, &first);
   fee
 }
 pub fn quote(e: Env) -> u64 {
   e.storage().persistent().get(&Key::Left).unwrap()
 }
}
"""


ROTATION = """
impl Rotate {
    pub fn reset(e: Env, start: u64) {
        let s = e.storage().persistent();
        s.set(&Key::A, &start);
        s.set(&Key::B, &(start + 1));
        s.set(&Key::C, &(start + 5));
    }
    pub fn roll(e: Env, n: u64) -> u64 {
        let s = e.storage().persistent();
        let a: u64 = s.get(&Key::A).unwrap();
        let b: u64 = s.get(&Key::B).unwrap();
        let c: u64 = s.get(&Key::C).unwrap();
        s.set(&Key::A, &(b - n));
        s.set(&Key::B, &(c - n));
        s.set(&Key::C, &(a - n));
        s.get(&Key::C).unwrap()
    }
}
"""


def infer(source, selected=None):
    methods = []
    effects = storage_effects.extract(source)
    for name, row in effects["endpoints"].items():
        args = [dict(name=k, type=v) for k, v in row["inputs"].items()]
        types = storage_effects.result_types(row["output"])
        outputs = [{"tuple": {"value_types": types}}] if len(types) > 1 else types
        methods.append(dict(name=name, abi=dict(name=name, inputs=args, outputs=outputs)))
    scan = dict(packages={"synthetic": dict(endpoints=methods)})
    return protocol_accounting.infer(scan, {"synthetic": source}, selected)


def spread(high, low):
    a, b = {"storage": "left"}, {"storage": "right"}
    return {"and": [{"le": [a, {"add": [b, high]}]}, {"le": [b, {"add": [a, low]}]}]}


class Spreads(unittest.TestCase):
    def test_inventory(self):
        for kind in ("u32", "u64", "u128", "i32", "i64", "i128"):
            with self.subTest(kind=kind):
                source = SOURCE.replace("u64", kind)
                row, = infer(source)
                self.assertEqual(row["predicate"], spread(8, 7))
                doc = row["stateful"]["specification"]
                self.assertEqual(doc["initializers"], ["new"])
                self.assertEqual(doc["transitions"], ["deposit", "quote", "settle"])
                self.assertEqual(set(doc["postconditions"]), {"deposit", "new", "quote", "settle"})
                self.assertEqual(row["intent"], "inferred")
                self.assertFalse(row["locked"])
                self.assertEqual((row["proof"], row["correspondence"]), ("open", "open"))
                self.assertIn("settle#L", row["citation"])
                slot_invariants.check_effects(doc, storage_effects.extract(source))
        self.assertFalse(infer(SOURCE, ["synthetic::new", "synthetic::settle"]))

    def test_all_initializers_and_unbounded_drift(self):
        initial = SOURCE[SOURCE.index(" pub fn new"):SOURCE.index(" pub fn deposit")]
        second = initial.replace("fn new", "fn restart").replace("start + 7", "start + 13")
        source = SOURCE.replace(" pub fn deposit", second + " pub fn deposit")
        self.assertEqual(infer(source)[0]["predicate"], spread(14, 13))
        # Two different reflections compose to a translation with unbounded drift
        # in the unguarded model. No finite pair of bounds is supported.
        settle = SOURCE[SOURCE.index(" pub fn settle"):SOURCE.index(" pub fn quote")]
        other = settle.replace("fn settle", "fn alternate").replace("debit + 1", "debit + 2")
        changed = SOURCE.replace(" pub fn quote", other + " pub fn quote")
        self.assertFalse(infer(changed))
        with self.assertRaisesRegex(CheckError, "no bounded"):
            protocol_spreads.infer(storage_effects.extract(changed))

    def test_independent_inputs(self):
        changed = SOURCE.replace("settle(e: Env, n: u64)", "settle(e: Env, n: u64, m: u64)")
        changed = changed.replace("a.checked_sub(n)", "a.checked_sub(m)")
        self.assertFalse(infer(changed))

    def test_negative_upper_bound(self):
        # The two possible differences are -7 and -2.
        source = SOURCE.replace("debit + 1", "debit.checked_sub(9).unwrap()")
        a, b = {"storage": "left"}, {"storage": "right"}
        self.assertEqual(infer(source)[0]["predicate"], {"and": [
            {"le": [{"add": [a, 2]}, b]}, {"le": [b, {"add": [a, 7]}]}]})

    def test_three_way_dependency(self):
        def limits(predicate):
            if "and" in predicate:
                for child in predicate["and"]:
                    yield from limits(child)
            else:
                lhs, rhs = predicate["le"]
                operand, limit = rhs["add"]
                yield lhs["storage"], operand["storage"], limit
        self.assertEqual(set(limits(infer(ROTATION)[0]["predicate"])),
                         {("a", "b", 5), ("b", "c", 5), ("c", "a", 5),
                          ("b", "a", 4), ("c", "b", 4), ("a", "c", 4)})
        # A and B have cancelling deltas but depend on an unbounded B-C spread.
        changed = ROTATION.replace("roll(e: Env, n: u64)", "roll(e: Env, n: u64, m: u64)")
        changed = changed.replace("a - n", "a - m")
        with self.assertRaisesRegex(CheckError, "no bounded"):
            protocol_spreads.infer(storage_effects.extract(changed))


if __name__ == "__main__":
    class Replay(unittest.TestCase):
        def test_wrong_bound_refuted(self):
            with tempfile.TemporaryDirectory() as work:
                doc = infer(SOURCE)[0]["stateful"]["specification"]
                doc["predicate"] = spread(8, 6)
                path = Path(work) / "changed.json"
                write_json(path, doc)
                result = slot_invariants.verify(path, Path(work) / "proof", storage_effects.extract(SOURCE), ROOT)
                self.assertEqual(result["status"], "refuted_under_model")
                self.assertEqual(result["counterexample"]["initializer"], "new")
                self.assertIn("SlotModel.refuted", result["theorem_types"])

        def test_mixed_histories(self):
            for source in (SOURCE, SOURCE.replace("u64", "i64"), ROTATION):
                with self.subTest(source=source[:60]), tempfile.TemporaryDirectory() as work:
                    doc = infer(source)[0]["stateful"]["specification"]
                    path = Path(work) / "inferred.json"
                    write_json(path, doc)
                    result = slot_invariants.verify(path, Path(work) / "proof", storage_effects.extract(source), ROOT)
                    self.assertEqual(result["status"], "checked_under_model")
                    self.assertEqual(result["correspondence"], "open")
                    self.assertIn("SlotModel.history_preserves", result["theorem_types"])
                    for name in doc["transitions"]:
                        self.assertIn("SlotModel.history_call_" + name, result["theorem_types"])
                        self.assertEqual(result["successful_calls"][name]["status"], "witnessed_under_model")

    unittest.main()
