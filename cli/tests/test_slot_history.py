"""Reconcile slot balances against observable call arguments and return values."""
from pathlib import Path
import tempfile
import unittest

from srbl_core import protocol_accounting, slot_history, slot_invariants, storage_effects
from srbl_core.execution import CheckError, run, write_json

ROOT = Path(__file__).resolve().parents[2]
SOURCE = """
impl Synthetic {
    pub fn reset(e: Env) {
        let s = e.storage().persistent();
        s.set(&Key::Units, &0u64);
        s.set(&Key::Reserve, &0u64);
    }
    pub fn issue(e: Env, gross: u64, fee: u64) -> (u64, u64) {
        let s = e.storage().persistent();
        let a: u64 = s.get(&Key::Units).unwrap();
        let b: u64 = s.get(&Key::Reserve).unwrap();
        let net = gross.checked_sub(fee).unwrap();
        let next = a.checked_add(net).unwrap();
        s.set(&Key::Units, &next);
        s.set(&Key::Reserve, &(b + net));
        (next, net)
    }
    pub fn spend(e: Env, n: u64) -> u64 {
        let s = e.storage().persistent();
        let a: u64 = s.get(&Key::Units).unwrap();
        let b: u64 = s.get(&Key::Reserve).unwrap();
        s.set(&Key::Units, &(a - n));
        s.set(&Key::Reserve, &(b - n));
        n
    }
    pub fn charge(e: Env) {
        let s = e.storage().persistent();
        let a: u64 = s.get(&Key::Units).unwrap();
        let b: u64 = s.get(&Key::Reserve).unwrap();
        s.set(&Key::Units, &(a - 1));
        s.set(&Key::Reserve, &(b - 1));
    }
    pub fn rebase(e: Env, target: u64) -> (u64, u64) {
        let s = e.storage().persistent();
        let previous: u64 = s.get(&Key::Units).unwrap();
        s.set(&Key::Units, &target);
        s.set(&Key::Reserve, &target);
        (previous, target)
    }
    pub fn snapshot(e: Env) -> u64 {
        e.storage().persistent().get(&Key::Units).unwrap()
    }
}
"""


def proposal(source):
    methods = []
    effects = storage_effects.extract(source)
    for name, row in effects["endpoints"].items():
        args = [dict(name=k, type=v) for k, v in row["inputs"].items()]
        types = storage_effects.result_types(row["output"])
        outputs = [{"tuple": {"value_types": types}}] if len(types) > 1 else types
        methods.append(dict(name=name, abi=dict(name=name, inputs=args, outputs=outputs)))
    scan = dict(packages={"synthetic": dict(endpoints=methods)})
    row, = protocol_accounting.infer(scan, {"synthetic": source})
    return row["stateful"]["specification"], effects


class Histories(unittest.TestCase):
    def test_receipt_formulas(self):
        doc, effects = proposal(SOURCE)
        claims = slot_history.infer(doc, effects)
        self.assertEqual(claims["units"]["changes"], {
            "charge": [{"constant": -1}],
            "issue": [{"result": 1, "coefficient": 1}],
            "spend": [{"result": 0, "coefficient": -1}],
            "rebase": [{"argument": "target", "coefficient": 1}, {"result": 0, "coefficient": -1}],
            "snapshot": [],
        })
        self.assertEqual(claims["reserve"], {"status": "open", "unsupported_transitions": ["rebase"]})
        source, _, names = slot_invariants.compile_invariant(doc, effects)
        self.assertIn("SlotModel.history_net_units", names)
        self.assertNotIn("SlotModel.history_net_reserve", names)
        self.assertNotIn("s.f_", source[source.index("def delta_units"):source.index("theorem next_charge")])

    def test_result_order(self):
        doc, effects = proposal(SOURCE.replace("(next, net)", "(net, next)"))
        self.assertEqual(slot_history.infer(doc, effects)["units"]["changes"]["issue"],
                         [{"result": 0, "coefficient": 1}])

    def test_hidden_and_fractional_changes(self):
        hidden = SOURCE.replace("(previous, target)", "(target, target)")
        doubled = SOURCE.replace("(previous, target)", "(previous + previous, target)")
        for source in (hidden, doubled):
            doc, effects = proposal(source)
            claims = slot_history.infer(doc, effects)
            self.assertTrue(all(c["status"] == "open" for c in claims.values()))
            self.assertNotIn("SlotModel.history_net_units", slot_invariants.compile_invariant(doc, effects)[2])


if __name__ == "__main__":
    class Replay(unittest.TestCase):
        def test_audit(self):
            for source in (SOURCE, SOURCE.replace("u64", "i64")):
                with self.subTest(signed="i64" in source), tempfile.TemporaryDirectory() as work:
                    doc, effects = proposal(source)
                    path = Path(work) / "inferred.json"
                    write_json(path, doc)
                    proof = slot_invariants.verify(path, Path(work) / "proof", effects, ROOT)
                    self.assertEqual(proof["status"], "checked_under_model")
                    self.assertEqual(proof["correspondence"], "open")
                    self.assertIn("SlotModel.receipts_length", proof["theorem_types"])
                    self.assertIn("SlotModel.receipt_net_units", proof["theorem_types"])
                    claims = proof["history_accounting"]
                    self.assertEqual(claims["reserve"]["status"], "open")
                    self.assertIn(claims["units"]["theorem"], proof["theorem_types"])
                    self.assertEqual(claims["units"]["status"], "checked_under_model")

        def test_receipts_and_mutations(self):
            doc, effects = proposal(SOURCE)
            source, _, _ = slot_invariants.compile_invariant(doc, effects)
            examples = """
open SlotModel
def mixed : List Request :=
  [.call_issue 12 3, .call_spend 15, .call_rebase 20, .call_charge,
   .call_issue 2 4, .call_spend 5, .call_snapshot]
example : receipts ⟨0, 0⟩ mixed =
    [.ok_issue 12 3 (9, 9), .rollback, .ok_rebase 20 (9, 20), .ok_charge,
     .rollback, .ok_spend 5 5, .ok_snapshot 14] := by rfl
example : ((receipts ⟨0, 0⟩ mixed).map delta_units).sum = 14 := by decide
example : (mixed.foldl attempt ⟨0, 0⟩).f_units = 14 := by decide
#assert_module_standard_axioms
"""
            with tempfile.TemporaryDirectory() as work:
                src = Path(work) / "Trace.lean"
                log = Path(work) / "lean.log"
                src.write_text(source + examples)
                run(["lake", "env", "lean", "--root", work, src], ROOT, log, timeout=90)
                for good, bad in (("r.2 : Int", "r.1 : Int"), (".rollback => 0", ".rollback => 1")):
                    with self.subTest(mutation=bad):
                        self.assertIn(good, source)
                        src.write_text(source.replace(good, bad, 1))
                        with self.assertRaises(CheckError):
                            run(["lake", "env", "lean", "--root", work, src], ROOT, log, timeout=90)
                        self.assertIn("omega", log.read_text())

    unittest.main()
