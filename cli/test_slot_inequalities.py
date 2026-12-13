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


GUARDED = """
impl Reserve {
    pub fn reset(e: Env, x: u64) {
        let s = e.storage().persistent();
        s.set(&Key::A, &x);
        s.set(&Key::B, &(x + 5));
    }
    pub fn adjust(e: Env, gross: u64, net: u64) -> u64 {
        let s = e.storage().persistent();
        let a: u64 = s.get(&Key::A).unwrap();
        let b: u64 = s.get(&Key::B).unwrap();
        s.set(&Key::A, &(a + net));
        s.set(&Key::B, &(b + gross));
        gross.checked_sub(net).unwrap()
    }
}
"""

GUARDED_WEIGHTED = GUARDED.replace("s.set(&Key::B, &(x + 5));", """
        let twice = x + x;
        s.set(&Key::B, &(twice + 5));""").replace("gross.checked_sub(net).unwrap()", """
        let twice = net + net;
        let rest = gross.checked_sub(twice).unwrap();
        rest""")
GUARDED_REVERSED = GUARDED.replace("gross.checked_sub(net)", "net.checked_sub(gross)")
GUARDED_STATE = GUARDED.replace("gross: u64, net", "net").replace("b + gross", "b + a").replace(
    "gross.checked_sub(net)", "a.checked_sub(net)")
GUARDED_CONSTANT = GUARDED.replace("gross: u64, net: u64", "gross: u64").replace("a + net", "a + 1").replace(
    "gross.checked_sub(net)", "gross.checked_sub(1)")
GUARDED_INITIAL = """
impl Reserve {
    pub fn reset(e: Env, gross: u64, net: u64) -> u64 {
        let s = e.storage().persistent();
        s.set(&Key::A, &net);
        s.set(&Key::B, &gross);
        gross.checked_sub(net).unwrap()
    }
    pub fn fund(e: Env, n: u64) {
        let s = e.storage().persistent();
        let b: u64 = s.get(&Key::B).unwrap();
        s.set(&Key::B, &(b + n));
    }
}
"""


def signed_upper(bits):
    # A successful addition of MAX to (gross - net) implies gross <= net.
    return GUARDED.replace("u64", f"i{bits}").replace(
        "gross.checked_sub(net).unwrap()",
        f"let delta = gross.checked_sub(net).unwrap();\n        delta.checked_add({2**(bits-1)-1}).unwrap()")


SIGNED_LOWER = GUARDED.replace("u64", "i32").replace("gross.checked_sub(net).unwrap()", """
        let delta = gross.checked_sub(net).unwrap();
        let shifted = delta.checked_sub(2147483647).unwrap();
        shifted.checked_sub(1).unwrap()""")
SIGNED_INIT = GUARDED_INITIAL.replace("u64", "i64").replace("b + n", "b + 1").replace(
    "gross.checked_sub(net).unwrap()", """
        let delta = net.checked_sub(gross).unwrap();
        delta.checked_add(9223372036854775807).unwrap()""")
SIGNED_TUPLE = signed_upper(32).replace("-> i32", "-> (i32, i64)").replace(
    "net: i32", "net: i32, other: i64").replace(
    "delta.checked_add(2147483647).unwrap()", "(delta.checked_add(2147483647).unwrap(), other)")
SIGNED = RESERVES.replace("u64", "i128").replace("checked_add(n)", "checked_add(1i128)")
ASYMMETRIC = RESERVES.replace("a + twice", "a + triple").replace("c + triple", "c + twice")
UPPER = RESERVES.replace("checked_add(n)", "checked_sub(n)")


class Inequalities(unittest.TestCase):
    def test_guard_dependent(self):
        a, b = {"storage": "a"}, {"storage": "b"}
        for source in (GUARDED, GUARDED_STATE, GUARDED_CONSTANT):
            self.assertEqual(proposal(source)["predicate"], {"le": [{"add": [a, 5]}, b]})
        self.assertEqual(proposal(GUARDED_REVERSED)["predicate"], {"le": [b, {"add": [a, 5]}]})
        self.assertEqual(proposal(GUARDED_WEIGHTED)["predicate"],
                         {"le": [{"add": [scaled(2, "a"), 5]}, b]})
        self.assertEqual(proposal(GUARDED_INITIAL)["predicate"], {"le": [a, b]})
        for source in (GUARDED.replace("checked_sub", "checked_add"),
                       GUARDED.replace("u64", "i64"), GUARDED_INITIAL.replace("checked_sub", "checked_add")):
            with self.subTest(source=source), self.assertRaises(CheckError):
                proposal(source)

    def test_guard_rejections(self):
        impossible = GUARDED.replace("gross.checked_sub(net).unwrap()",
                                     "let plus = gross + 1;\n        gross.checked_sub(plus).unwrap()")
        with self.assertRaisesRegex(CheckError, "infeasible unsigned subtraction guards"):
            proposal(impossible)
        extra = "".join(f"r{i}: u64, " for i in range(60))
        with self.assertRaisesRegex(CheckError, "dimension budget"):
            proposal(GUARDED.replace("gross: u64,", extra + "gross: u64,"))

    def test_signed_guards(self):
        a, b = {"storage": "a"}, {"storage": "b"}
        for source in (signed_upper(32), signed_upper(64), signed_upper(128), SIGNED_TUPLE):
            self.assertEqual(proposal(source)["predicate"], {"le": [b, {"add": [a, 5]}]})
        self.assertEqual(proposal(SIGNED_LOWER)["predicate"], {"le": [{"add": [a, 5]}, b]})
        self.assertEqual(proposal(SIGNED_INIT)["predicate"], {"le": [a, b]})

    def test_signed_guard_rejections(self):
        # Dropping the final subtraction admits delta = -1. Using MAX-1
        # admits delta = 1. Neither supports a monotonic difference.
        for source in (SIGNED_LOWER.replace("shifted.checked_sub(1).unwrap()", "shifted"),
                       signed_upper(32).replace("2147483647", "2147483646"),
                       SIGNED_LOWER.replace("let b: i32 = s.get(&Key::B).unwrap();", "let b = gross + 1;")):
            with self.subTest(source=source), self.assertRaisesRegex(CheckError, "no inductive"):
                proposal(source)
        impossible = signed_upper(32).replace("delta.checked_add(2147483647).unwrap()", """
        let high = delta.checked_add(2147483647).unwrap();
        let low = high.checked_add(2147483647).unwrap();
        low.checked_add(2147483647).unwrap()""")
        with self.assertRaisesRegex(CheckError, "infeasible signed arithmetic guards"):
            proposal(impossible)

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
        for source in (RESERVES, GUARDED, GUARDED_INITIAL, GUARDED_STATE, SIGNED_LOWER, SIGNED_INIT):
            with self.subTest(source=source):
                self.check_repository(source)

    def check_repository(self, source):
        methods = []
        for name, row in storage_effects.extract(source)["endpoints"].items():
            inputs = [dict(name=k, type=v) for k, v in row["inputs"].items()]
            outputs = storage_effects.result_types(row["output"])
            methods.append(dict(name=name, abi=dict(name=name, inputs=inputs, outputs=outputs)))
        scan = dict(packages={"reserve": dict(endpoints=methods)})
        inferred, = protocol_accounting.infer(scan, {"reserve": source})
        self.assertEqual(inferred["stateful"]["specification"], dict(proposal(source), id=inferred["id"]))
        self.assertEqual(inferred["status"], "open")
        self.assertFalse(inferred["locked"])
        self.assertEqual(inferred["intent"], "inferred")
        self.assertEqual(inferred["correspondence"], "open")


if __name__ == "__main__":
    class Replay(unittest.TestCase):
        def test_audited_induction(self):
            for source in (GUARDED, GUARDED_WEIGHTED, GUARDED_INITIAL, GUARDED_STATE, GUARDED_CONSTANT,
                           GUARDED_REVERSED, RESERVES, SIGNED, ASYMMETRIC, UPPER,
                           signed_upper(32), signed_upper(64), signed_upper(128),
                           SIGNED_LOWER, SIGNED_INIT, SIGNED_TUPLE):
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
