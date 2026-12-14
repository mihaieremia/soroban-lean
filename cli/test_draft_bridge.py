import unittest

from srbl_core import draft_bridge
from srbl_core.draft_bridge import Unsupported

TYPES = """namespace market
/-- [market::Market]
    Visibility: public -/
@[rust_type "market::Market"]
structure Market where
  cash : Std.I128
  supplied : Std.I128

/-- [market::DataKey]
    Visibility: public -/
@[discriminant isize, rust_type "market::DataKey"]
inductive DataKey where
| Market : sdk_shim.Address → DataKey

end market
"""

DEPOSIT = """/-- [market::{market::Pool}::deposit]:
    Source: 'src/lib.rs', lines 21:4-26:5
    Visibility: public -/
def Pool.deposit
  (e : sdk_shim.Env) (asset : sdk_shim.Address) (amount : Std.I128) :
  Result Unit
  := do
  let s ← sdk_shim.Env.storage e
  let p ← sdk_shim.storage.Storage.persistent s
  let o ←
    sdk_shim.storage.Persistent.get Market p (DataKey.Market asset)
  let m ← core.option.Option.unwrap o
  let o1 ← lift (I128.checked_add m.cash amount)
  let i ← core.option.Option.unwrap o1
  let p1 ← sdk_shim.storage.Storage.persistent s
  sdk_shim.storage.Persistent.set p1 (DataKey.Market asset)
    { m with cash := i }
"""


def funs(*bodies):
    return "namespace market\n\n" + "\n".join(bodies) + "\nend market\n"


def predicate(amount="amount", sign=1):
    return dict(operation="keyed_member_reconciliation",
                collection=dict(kind="keyed_member", storage="persistent", field="DataKey::Market(_)",
                                entry_type="Market", member="cash", key="asset"),
                relation=dict(eq=[{"member": "post"},
                                  {"add": [{"member": "pre"}, {"sum": [dict(sign=sign, amount=amount)]}]}]))


ROOT = "market.Pool.deposit"
INPUTS = ["e", "asset", "amount"]


class DraftBridgeTest(unittest.TestCase):
    def test_declarations_keep_namespace_and_docs(self):
        names = [(n, k) for n, k, _ in draft_bridge.declarations(TYPES)]
        self.assertEqual(names, [("market.Market", "structure"), ("market.DataKey", "inductive")])
        (name, kind, block), = draft_bridge.declarations(funs(DEPOSIT))
        self.assertEqual((name, kind), (ROOT, "def"))
        self.assertTrue(block.startswith("/-- [market::{market::Pool}::deposit]"))

    def test_binding_table(self):
        table = draft_bridge.bind(predicate(), ROOT, funs(DEPOSIT), TYPES, INPUTS)
        self.assertEqual((table["entry"], table["key"], table["member"], table["storage"], table["sdk"]),
                         ("market.Market", "market.DataKey", "cash", "Persistent", "sdk_shim"))
        self.assertEqual(table["deltas"], [(1, "amount")])
        self.assertEqual(table["reaching"], [ROOT])

    def test_obligation_guards_the_entry_write(self):
        table = draft_bridge.bind(predicate(sign=-1), ROOT, funs(DEPOSIT), TYPES, INPUTS)
        table["pers"] = "sdk_shim.storage.Persistent"
        table["opens"] = ["market"]
        header, statement, proof = draft_bridge.program(0, table, "")
        self.assertIn("read p (DataKey.Market asset)", header)
        self.assertIn("write p1 (DataKey.Market asset)", header)
        self.assertNotIn("Persistent.get", header.split("namespace Bridge0")[1])
        self.assertIn("v.cash.val = st.cash.val - (amount).val) write", statement)
        self.assertIn("(∀ p k, read p k = ok (some st)) →", statement)
        self.assertTrue(proof.rstrip().endswith("draft_bridge"))

    def test_computed_local_delta_is_not_bridged(self):
        with self.assertRaisesRegex(Unsupported, "computed local"):
            draft_bridge.bind(predicate(amount="net"), ROOT, funs(DEPOSIT), TYPES, INPUTS)

    def test_second_write_is_not_bridged(self):
        twice = DEPOSIT.replace("    { m with cash := i }",
                                "    { m with cash := i }\n  sdk_shim.storage.Persistent.set p1 (DataKey.Market asset) m")
        with self.assertRaisesRegex(Unsupported, "2 persistent writes"):
            draft_bridge.bind(predicate(), ROOT, funs(twice), TYPES, INPUTS)

    def test_helper_on_the_path_is_parametrized(self):
        helper = """/-- [market::save]:
    Visibility: public -/
def save (p : sdk_shim.storage.Persistent) (asset : sdk_shim.Address) (m : Market) : Result Unit := do
  sdk_shim.storage.Persistent.set p (DataKey.Market asset) m
"""
        root = DEPOSIT.replace("  sdk_shim.storage.Persistent.set p1 (DataKey.Market asset)\n",
                               "  save p1 asset\n")
        table = draft_bridge.bind(predicate(), ROOT, funs(helper, root), TYPES, INPUTS)
        self.assertEqual(table["reaching"], ["market.Pool.deposit", "market.save"])
        table.update(pers="sdk_shim.storage.Persistent", opens=["market"])
        header, _, proof = draft_bridge.program(0, table, "")
        self.assertIn("(C.market.save read write) p1 asset", header)
        self.assertLess(header.index("def C.market.save"), header.index("def C.market.Pool.deposit"))
        self.assertIn("simp only [C.market.Pool.deposit, C.market.save,", proof)

    def test_recursive_helper_is_not_bridged(self):
        loop = """/-- [market::spin]:
    Visibility: public -/
def spin (p : sdk_shim.storage.Persistent) (asset : sdk_shim.Address) (m : Market) : Result Unit := do
  let _ ← spin p asset m
  sdk_shim.storage.Persistent.set p (DataKey.Market asset) m
"""
        root = DEPOSIT.replace("  sdk_shim.storage.Persistent.set p1 (DataKey.Market asset)\n",
                               "  spin p1 asset\n")
        with self.assertRaisesRegex(Unsupported, "recursive"):
            draft_bridge.bind(predicate(), ROOT, funs(loop, root), TYPES, INPUTS)

    def test_unknown_entry_type_is_not_bridged(self):
        bad = dict(predicate(), collection=dict(predicate()["collection"], entry_type="State"))
        with self.assertRaisesRegex(Unsupported, "binds to 0 Aeneas types"):
            draft_bridge.bind(bad, ROOT, funs(DEPOSIT), TYPES, INPUTS)

    def test_no_read_on_the_path_is_not_bridged(self):
        blind = DEPOSIT.replace("sdk_shim.storage.Persistent.get Market p (DataKey.Market asset)",
                                "sdk_shim.storage.Persistent.get Std.I128 p (DataKey.Market asset)")
        with self.assertRaisesRegex(Unsupported, "no extracted read"):
            draft_bridge.bind(predicate(), ROOT, funs(blind), TYPES, INPUTS)


if __name__ == "__main__":
    unittest.main()
