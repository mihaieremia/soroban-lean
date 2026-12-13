"""Affine accounting inference over synthetic ordered numeric effects."""
from pathlib import Path
import tempfile
import unittest

from srbl_core import protocol_accounting, slot_invariants, slot_relations, storage_effects
from srbl_core.execution import CheckError, write_json

ROOT = Path(__file__).resolve().parents[1]
WEIGHTED = """
impl Weights {
    pub fn reset(e: Env, seed: u64) {
        let s = e.storage().persistent();
        let twice = seed + seed;
        s.set(&Key::A, &twice);
        let triple = twice + seed;
        s.set(&Key::B, &(triple + 7));
    }
    pub fn increase(e: Env, x: u64) -> (u64, u64) {
        let s = e.storage().persistent();
        let a: u64 = s.get(&Key::A).unwrap();
        let b: u64 = s.get(&Key::B).unwrap();
        let twice = x + x;
        let next = a.checked_add(twice).unwrap();
        s.set(&Key::A, &next);
        s.set(&Key::B, &(b + twice));
        let tmp: u64 = s.get(&Key::B).unwrap();
        s.set(&Key::B, &(tmp + x));
        (a, s.get(&Key::B).unwrap())
    }
    pub fn read(e: Env) -> u64 {
        e.storage().persistent().get(&Key::A).unwrap()
    }
}
"""

# The rotation preserves each equality only in the presence of the other.
ROTATE = """
impl Rotate {
    pub fn initialize(e: Env) {
        let s = e.storage().persistent();
        s.set(&Key::A, &0u64);
        s.set(&Key::B, &0u64);
        s.set(&Key::C, &0u64);
    }
    pub fn rotate(e: Env) {
        let s = e.storage().persistent();
        let a: u64 = s.get(&Key::A).unwrap();
        let b: u64 = s.get(&Key::B).unwrap();
        let c: u64 = s.get(&Key::C).unwrap();
        s.set(&Key::A, &(b + 1));
        s.set(&Key::B, &(c + 1));
        s.set(&Key::C, &(a + 1));
    }
}
"""


def proposal(source):
    effects = storage_effects.extract(source)
    doc = dict(slot_relations.infer(effects), id="inferred", postconditions=slot_relations.observations(effects))
    slot_invariants.check_effects(doc, effects)
    return doc


class Affine(unittest.TestCase):
    def test_exact_coefficients(self):
        doc = proposal(WEIGHTED)
        self.assertEqual(doc["predicate"], {"eq": [
            {"add": [{"scale": [3, {"storage": "a"}]}, 14]},
            {"scale": [2, {"storage": "b"}]}]})
        self.assertEqual(doc["initializers"], ["reset"])
        self.assertEqual(doc["transitions"], ["increase", "read"])
        self.assertEqual(doc["postconditions"]["read"], {"and": [
            {"eq": [{"post": "a"}, {"pre": "a"}]},
            {"and": [{"eq": [{"post": "b"}, {"pre": "b"}]},
                     {"eq": [{"result": 0}, {"pre": "a"}]}]}]})

    def test_large_constant(self):
        offset = 2 ** 100 + 1
        doc = proposal(WEIGHTED.replace("u64", "u128").replace("triple + 7", f"triple + {offset}"))
        self.assertEqual(doc["predicate"]["eq"][0]["add"][1], 2 * offset)

    def test_accounting_path(self):
        for source in (WEIGHTED, WEIGHTED.replace("u64", "i128"), ROTATE):
            methods = []
            for name, row in storage_effects.extract(source)["endpoints"].items():
                inputs = [dict(name=k, type=v) for k, v in row["inputs"].items()]
                types = storage_effects.result_types(row["output"])
                outputs = [{"tuple": {"value_types": types}}] if len(types) > 1 else types
                methods.append(dict(name=name, abi=dict(name=name, inputs=inputs, outputs=outputs)))
            scan = dict(packages={"weights": dict(endpoints=methods)})
            inferred, = protocol_accounting.infer(scan, {"weights": source})
            self.assertEqual(inferred["stateful"]["specification"], dict(proposal(source), id=inferred["id"]))
            self.assertEqual(inferred["status"], "open")
            self.assertEqual(inferred["intent"], "inferred")
            self.assertEqual(inferred["correspondence"], "open")

    def test_joint_induction(self):
        predicate = proposal(ROTATE)["predicate"]
        self.assertEqual(predicate, {"and": [
            {"eq": [{"storage": "a"}, {"storage": "b"}]},
            {"eq": [{"storage": "a"}, {"storage": "c"}]}]})

    def test_alternate_initializers(self):
        init = WEIGHTED[WEIGHTED.index("pub fn reset"):WEIGHTED.index("pub fn increase")]
        source = WEIGHTED.replace("pub fn increase", init.replace("reset", "restart") + "pub fn increase")
        self.assertEqual(proposal(source)["initializers"], ["reset", "restart"])
        with self.assertRaises(CheckError):
            proposal(source.replace("triple + 7", "triple + 8", 1))

    def test_no_relation(self):
        for text in (WEIGHTED.replace("tmp + x", "tmp + twice"),
                     WEIGHTED.replace("x: u64", "x: u64, y: u64").replace("tmp + x", "tmp + y"),
                     ROTATE.replace("a + 1", "a + 2"),
                     ROTATE.replace("+ 1", "+ 0").replace("0u64", "9u64"),
                     WEIGHTED.replace("a.checked_add(twice)", "a.checked_mul(twice)")):
            with self.subTest(source=text), self.assertRaises(CheckError):
                proposal(text)


if __name__ == "__main__":
    class Replay(unittest.TestCase):
        def test_lean(self):
            for source in (WEIGHTED, WEIGHTED.replace("u64", "i128"), ROTATE):
                with self.subTest(source=source[:60]), tempfile.TemporaryDirectory() as work:
                    doc = proposal(source)
                    spec = Path(work) / "candidate.json"
                    write_json(spec, doc)
                    effects = storage_effects.extract(source)
                    result = slot_invariants.verify(spec, Path(work) / "proof", effects, ROOT)
                    self.assertEqual(result["status"], "checked_under_model")
                    self.assertEqual(result["correspondence"], "open")
                    self.assertIn("SlotModel.history_preserves", result["theorem_types"])
                    for name in doc["transitions"]:
                        self.assertIn("SlotModel.history_call_" + name, result["theorem_types"])
    unittest.main()
