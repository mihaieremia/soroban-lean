"""Accounting hypotheses are conditional on checked source shapes and model assumptions."""
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest

from srbl_core import hybrid_models, protocol_accounting, slot_invariants, storage_effects, storage_invariants
from srbl_core.execution import CheckError, write_json

ROOT = Path(__file__).resolve().parents[1]
MAP = (ROOT / "tests/workflow/accounting.rs").read_text()
SLOTS = (ROOT / "tests/workflow/slots.rs").read_text()
TRANSFER = (ROOT / "tests/transfer/src/lib.rs").read_text()
PAIR = """
impl Bank {
    pub fn reset(e: Env) {
        let s = e.storage().persistent();
        s.set(&Key::Left, &9u64);
        s.set(&Key::Right, &4u64);
    }
    pub fn move_units(e: Env, qty: u64) {
        let s = e.storage().persistent();
        let x: u64 = s.get(&Key::Left).unwrap();
        let y: u64 = s.get(&Key::Right).unwrap();
        let new_x = x.checked_sub(qty).unwrap();
        s.set(&Key::Left, &new_x);
        s.set(&Key::Right, &(y + qty));
    }
}
"""
TRIPLE = """
impl Issuance {
    pub fn reset(e: Env) {
        let s = e.storage().persistent();
        s.set(&Key::Left, &9u64);
        s.set(&Key::Right, &4u64);
        s.set(&Key::Total, &13u64);
    }
    pub fn grow_left(e: Env, qty: u64) {
        let s = e.storage().persistent();
        let x: u64 = s.get(&Key::Left).unwrap();
        let total: u64 = s.get(&Key::Total).unwrap();
        s.set(&Key::Total, &(total + qty));
        s.set(&Key::Left, &(x + qty));
    }
    pub fn grow_right(e: Env, qty: u64) {
        let s = e.storage().persistent();
        let y: u64 = s.get(&Key::Right).unwrap();
        let total: u64 = s.get(&Key::Total).unwrap();
        s.set(&Key::Total, &(total + qty));
        s.set(&Key::Right, &(y + qty));
    }
}
"""


MIRRORED = TRIPLE.replace(
    "s.set(&Key::Total, &13u64);",
    "s.set(&Key::Total, &13u64); s.set(&Key::Mirror, &13u64);"
).replace(
    "s.set(&Key::Total, &(total + qty));",
    """let mirror: u64 = s.get(&Key::Mirror).unwrap();
        s.set(&Key::Mirror, &(mirror + qty));
        s.set(&Key::Total, &(total + qty));"""
)


def inventory(source):
    methods = []
    for name, method in storage_effects.extract(source)["endpoints"].items():
        args = method["inputs"] if "inputs" in method else {
            "from": "Address", "to": "Address", "amount": "u64", "hook": "Address"}
        abi = dict(name=name, inputs=[dict(name=k, type=t.lower()) for k, t in args.items()], outputs=[])
        methods.append(dict(name=name, abi=abi))
    return dict(status="completed", packages={"p": dict(status="discovered", endpoints=methods)})


def infer(text, selected=None, scan=None):
    return protocol_accounting.infer(scan or inventory(text), {"p": text}, selected)


class Accounting(unittest.TestCase):
    def test_unbound_reads_reject_explicitly(self):
        # Only a final unsigned tail read is a result selector. Any other unbound
        # read, and any untracked operand, is an explicit rejection, not a KeyError.
        for output in ("i128", "u64"):
            row = dict(inputs={}, output=output, effects=[
                dict(op="get", field="a"), dict(op="set", field="b", value="x")])
            with self.assertRaises(CheckError):
                protocol_accounting._deltas(row)
        row = dict(inputs={}, output="i128", effects=[dict(op="get", field="a")])
        with self.assertRaises(CheckError):
            protocol_accounting._deltas(row)
        with self.assertRaises(CheckError):
            protocol_accounting._origin("x + n", {}, {"n": "u64"})

    def test_independent_laws(self):
        row, = infer(MIRRORED)
        a, b, mirror, total = ({"storage": k} for k in ("left", "right", "mirror", "total"))
        self.assertEqual(row["predicate"], {"and": [
            {"eq": [{"add": [a, b]}, mirror]}, {"eq": [mirror, total]}]})
        self.assertEqual(row["status"], "open")
        # A separate argument can change one copy independently.
        changed = MIRRORED.replace("qty: u64", "qty: u64, other: u64").replace(
            "mirror + qty", "mirror + other")
        self.assertEqual(infer(changed)[0]["predicate"], {"eq": [total, {"add": [a, b]}]})

    def test_map_by_effects(self):
        text = MAP.replace("deposit", "minted").replace("withdraw", "burned").replace("total", "supply")
        row, = infer(text)
        self.assertEqual(row["intent"], "inferred")
        self.assertFalse(row["locked"])
        self.assertEqual(row["status"], "open")
        self.assertIn(sha256(text.encode()).hexdigest(), row["citation"])
        self.assertIn("minted#L", row["citation"])
        self.assertTrue(row["assumptions"])
        item = row["stateful"]
        self.assertEqual(item["id"], row["id"])
        doc = item["specification"]
        self.assertEqual(doc["transitions"], dict(minted="credit", burned="debit", transfer="transfer"))
        storage_invariants.check_effects(doc, storage_effects.extract(text))
        self.assertEqual(hybrid_models.split(dict(format=hybrid_models.FORMAT, stateful=[item]),
                                             inventory(text))[1], [item])

    def test_no_partial_or_inconsistent_accounting(self):
        self.assertFalse(infer(MAP, ["p::deposit"]))
        self.assertFalse(infer(MAP.replace("prior + amount", "prior - amount")))
        self.assertFalse(infer(MAP.replace("unwrap_or(0)", "unwrap_or(1)")))
        self.assertFalse(infer(MAP + "pub fn unknown(e: Env) { extra(); }"))
        self.assertFalse(infer(MAP.replace("persistent()", "temporary()")))
        scan = inventory(MAP)
        scan["packages"]["p"]["endpoints"][0]["abi"]["outputs"] = ["u32"]
        self.assertFalse(infer(MAP, scan=scan))

    def test_slots(self):
        a, b, total = ({"storage": k} for k in ("left", "right", "total"))
        self.assertEqual(infer(PAIR)[0]["predicate"], {"eq": [{"add": [a, b]}, 13]})
        self.assertEqual(infer(TRIPLE)[0]["predicate"], {"eq": [total, {"add": [a, b]}]})
        self.assertEqual(infer(SLOTS)[0]["predicate"],
                         {"le": [{"add": [{"storage": "lower"}, 10]}, {"storage": "upper"}]})
        for text in (PAIR, TRIPLE, SLOTS):
            doc = infer(text)[0]["stateful"]["specification"]
            slot_invariants.compile_invariant(doc, storage_effects.extract(text))

    def test_distinct_inputs_and_reads(self):
        text = PAIR.replace("qty: u64", "qty: u64, other: u64").replace("y + qty", "y + other")
        self.assertFalse(infer(text))  # independent amounts cannot cancel
        self.assertFalse(infer(PAIR.replace("&new_x", "&y")))
        self.assertFalse(infer(PAIR.replace("&4u64", "&qty")))
        self.assertFalse(infer(PAIR.replace("unwrap();", "unwrap_or(0);")))

    def test_extracted_transfer(self):
        row, = infer(TRANSFER)
        self.assertEqual(row["stateful"]["kind"], "transfer")
        self.assertEqual(row["predicate"], {"balance_conservation": ["from", "to"]})
        self.assertFalse(infer(TRANSFER, []))
        self.assertFalse(infer(TRANSFER.replace('"check"', '"other"')))
        self.assertFalse(infer(TRANSFER.replace("checked_add(amount)", "checked_add(1)")))


if __name__ == "__main__":
    class LeanTests(unittest.TestCase):
        def test_induction(self):
            for text in (MAP, SLOTS, PAIR, TRIPLE, MIRRORED):
                with self.subTest(text=text[:40]), tempfile.TemporaryDirectory() as tmp:
                    doc = infer(text)[0]["stateful"]["specification"]
                    path = Path(tmp) / "inferred.json"
                    write_json(path, doc)
                    compiler = storage_invariants if text == MAP else slot_invariants
                    result = compiler.verify(path, Path(tmp) / "proof", storage_effects.extract(text), ROOT)
                    self.assertEqual(result["status"], "checked_under_model", result["diagnostics"])
                    self.assertTrue(any(k.endswith(".all_reachable") for k in result["theorem_types"]))
    unittest.main()
