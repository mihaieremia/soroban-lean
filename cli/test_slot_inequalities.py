"""General weighted inequalities over synthetic typed slot models."""
from pathlib import Path
import tempfile
import unittest

from srbl_core import protocol_accounting, slot_inequalities, slot_invariants, slot_relations, storage_effects
from srbl_core.execution import CheckError, write_json

ROOT = Path(__file__).resolve().parents[1]
RESERVES = """
impl Reserve {
    pub fn reset(e: Env, x: u64, y: u64) {
        let s = e.storage().persistent();
        s.set(&Key::A, &(x + x));
        s.set(&Key::B, &(y + y));
        let z = x + y;
        let twice = z + z;
        let triple = twice + z;
        s.set(&Key::C, &(triple + 7));
    }
    pub fn fund(e: Env, n: u64) -> u64 {
        let s = e.storage().persistent();
        let c: u64 = s.get(&Key::C).unwrap();
        let next = c.checked_add(n).unwrap();
        s.set(&Key::C, &next);
        next
    }
    pub fn issue(e: Env, n: u64) {
        let s = e.storage().persistent();
        let a: u64 = s.get(&Key::A).unwrap();
        let c: u64 = s.get(&Key::C).unwrap();
        let twice = n + n;
        let triple = twice + n;
        s.set(&Key::A, &(a + twice));
        s.set(&Key::C, &(c + triple));
    }
    pub fn redeem(e: Env, n: u64) {
        let s = e.storage().persistent();
        let b: u64 = s.get(&Key::B).unwrap();
        let c: u64 = s.get(&Key::C).unwrap();
        let twice = n + n;
        let triple = twice + n;
        s.set(&Key::B, &(b - twice));
        s.set(&Key::C, &(c - triple));
    }
}
"""


def proposal(source):
    effects = storage_effects.extract(source)
    doc = dict(slot_inequalities.infer(effects), id="weighted",
               postconditions=slot_relations.observations(effects))
    slot_invariants.check_effects(doc, effects)
    return doc


def scaled(n, field):
    return {"scale": [n, {"storage": field}]}


def weighted(a=3, b=3, c=2, offset=14):
    return {"le": [{"add": [scaled(a, "a"), {"add": [scaled(b, "b"), offset]}]}, scaled(c, "c")]}


SIGNED = RESERVES.replace("u64", "i128").replace("checked_add(n)", "checked_add(1i128)")
ASYMMETRIC = RESERVES.replace("a + twice", "a + triple").replace("c + triple", "c + twice")
UPPER = RESERVES.replace("checked_add(n)", "checked_sub(n)")


class Inequalities(unittest.TestCase):
    def test_numeric_weights(self):
        self.assertEqual(proposal(RESERVES)["predicate"], weighted())
        self.assertEqual(proposal(SIGNED)["predicate"], weighted())
        self.assertEqual(proposal(ASYMMETRIC)["predicate"], weighted(4, 9, 6, 42))
        self.assertEqual(proposal(UPPER)["predicate"], {"le": list(reversed(weighted()["le"]))})
        offset = 2 ** 100 + 11
        large = RESERVES.replace("u64", "u128").replace("triple + 7", f"triple + {offset}")
        self.assertEqual(proposal(large)["predicate"], weighted(offset=2 * offset))

    def test_weakest_initial_offset(self):
        init = RESERVES[RESERVES.index("    pub fn reset"):RESERVES.index("    pub fn fund")]
        alt = init.replace("reset", "restart").replace(" + 7", " + 2")
        doc = proposal(RESERVES.replace("    pub fn fund", alt + "    pub fn fund"))
        self.assertEqual(doc["initializers"], ["reset", "restart"])
        self.assertEqual(doc["predicate"], weighted(offset=4))

    def test_no_spurious_correlations(self):
        for text in (RESERVES.replace("u64", "i128"),  # signed n can reduce the reserve
                     RESERVES.replace("n: u64) ->", "n: u64, x: u64, y: u64) ->").replace(
                         "        next\n", """        s.set(&Key::A, &x);
        s.set(&Key::B, &y);
        next
"""),  # independent resets
                     RESERVES.replace("checked_add(n)", "checked_mul(n)"),
                     RESERVES.replace("unwrap();", "unwrap_or(0);")):
            with self.subTest(source=text), self.assertRaises(CheckError):
                proposal(text)

    def test_projection(self):
        # The square cone has one redundant constraint and a free fourth axis.
        constraints = [(1, 0, 1, 0), (-1, 0, 1, 0), (0, 1, 1, 0), (0, -1, 1, 0), (0, 0, 1, 0)]
        rays = [(x, y, 1, 0) for x in (-1, 1) for y in (-1, 1)]
        self.assertEqual(slot_inequalities._rays(4, constraints), rays)
        self.assertEqual(slot_inequalities._rays(4, constraints + [(0, 0, -1, 0)]), [])

    def test_repository_path(self):
        methods = []
        for name, row in storage_effects.extract(RESERVES)["endpoints"].items():
            inputs = [dict(name=k, type=v) for k, v in row["inputs"].items()]
            outputs = storage_effects.result_types(row["output"])
            methods.append(dict(name=name, abi=dict(name=name, inputs=inputs, outputs=outputs)))
        scan = dict(packages={"reserve": dict(endpoints=methods)})
        inferred, = protocol_accounting.infer(scan, {"reserve": RESERVES})
        self.assertEqual(inferred["stateful"]["specification"], dict(proposal(RESERVES), id=inferred["id"]))
        self.assertEqual(inferred["status"], "open")
        self.assertFalse(inferred["locked"])
        self.assertEqual(inferred["intent"], "inferred")
        self.assertEqual(inferred["correspondence"], "open")


if __name__ == "__main__":
    class Replay(unittest.TestCase):
        def test_audited_induction(self):
            for source in (RESERVES, SIGNED, ASYMMETRIC, UPPER):
                with self.subTest(source=source), tempfile.TemporaryDirectory() as work:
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
                        self.assertEqual(result["successful_calls"][name]["status"], "witnessed_under_model")

    unittest.main()
