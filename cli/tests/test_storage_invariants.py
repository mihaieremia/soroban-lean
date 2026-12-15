"""Portable controls for the persistent map accounting model."""
import copy
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError, run
from srbl_core.pipeline import read
from srbl_core.storage_effects import extract
from srbl_core.storage_invariants import check_effects, compile_invariant, verify


FIXTURES = Path(__file__).resolve().parents[2] / "tests"
SPEC = FIXTURES / "storage-invariants/shares.json"
SOURCE = (FIXTURES / "workflow/accounting.rs").read_text()


class AccountingTests(unittest.TestCase):
    def setUp(self):
        self.spec = read(SPEC)
        self.effects = extract(SOURCE)

    def test_exact_effects(self):
        check_effects(self.spec, self.effects)
        for before, after in (("prior + amount", "prior - amount"),
                              ("total + amount", "total + prior"),
                              ("sender - amount", "sender - sender"),
                              ("receiver + amount", "receiver + sender"),
                              ("from.clone()", "to.clone()"),
                              ("unwrap_or(0)", "unwrap_or(1)"),
                              ("&0u128", "&1u128")):
            with self.subTest(after=after), self.assertRaises(CheckError):
                changed = extract(SOURCE.replace(before, after))
                self.assertEqual(changed["status"], "supported")
                check_effects(self.spec, changed)

    def test_rename_and_retype(self):
        for ty in ("u32", "u64", "u128"):
            doc = copy.deepcopy(self.spec)
            doc["state"] = {"totalShares": ty, "balances": f"Map<Address,{ty}>"}
            changed = SOURCE.replace("prior", "previous").replace("account", "addr").replace("u128", ty)
            check_effects(doc, extract(changed))
            self.assertIn(f"2 ^ {ty[1:]}", compile_invariant(doc)[0])

    def test_all_steps_and_rollback(self):
        lean, names = compile_invariant(self.spec)
        self.assertIn("induction h with", lean)
        self.assertIn("rollback", lean)
        self.assertIn("StorageModel.all_reachable", names)
        self.assertIn("StorageModel.transfer_sdk", names)
        self.assertIn("StorageModel.represents_set", names)
        self.assertIn("StorageModel.init_initialize", names)
        self.assertIn("#assert_module_standard_axioms", lean)
        self.assertNotIn("sorry", lean)
        for name in self.spec["transitions"]:
            self.assertIn(f"StorageModel.preserve_{name}", names)
            self.assertIn(f"next_{name}", lean)
            self.assertIn(f"StorageModel.post_{name}", names)

    def test_schema_errors(self):
        for update in (dict(predicate={"eq": [1, 1]}), dict(initializers=["deposit"]),
                       dict(transitions={"write": "guess"}), dict(extra=True),
                       dict(transitions={"ok\n#check True": "credit"}),
                       dict(state={"totalShares": "u32", "balances": "Map<Address,u128>"})):
            with self.subTest(update=update), self.assertRaises(CheckError):
                compile_invariant(dict(self.spec, **update))

    def test_missing_transition(self):
        del self.effects["endpoints"]["transfer"]
        with self.assertRaisesRegex(CheckError, "every endpoint"):
            check_effects(self.spec, self.effects)

    def test_blocked_effects_stop_before_lean(self):
        with tempfile.TemporaryDirectory() as work:
            self.effects["fields"]["balances"]["storage"] = "temporary"
            out = Path(work) / "run"
            result = verify(SPEC, out, self.effects)
            self.assertEqual(result["effects_check"], "blocked")
            self.assertEqual(result["correspondence"], "open")
            self.assertNotIn("sha256", result)
            self.assertFalse((out / "Accounting.lean").exists())
            self.assertEqual(result, read(out / "report.json"))


if __name__ == "__main__":
    class LeanTests(unittest.TestCase):
        def test_symbolic_readback(self):
            source, _ = compile_invariant(read(SPEC))
            assertions = """
namespace StorageModel
example (s : State) (h : Valid s) (a : Address) (n : Nat) :
    balance (call_transfer s a a n).field_balances a = balance s.field_balances a := by
  rw [(post_transfer s h a a n a).2]
  split <;> simp <;> omega

example (s : State) (h : Valid s) (a b q : Address) (n : Nat) (ha : q ≠ a) (hb : q ≠ b) :
    balance (call_transfer s a b n).field_balances q = balance s.field_balances q := by
  rw [(post_transfer s h a b n q).2]
  simp [ha, hb]
end StorageModel
#assert_module_standard_axioms
"""
            with tempfile.TemporaryDirectory() as work:
                path = Path(work) / "Readback.lean"
                path.write_text(source + assertions)
                run(["lake", "env", "lean", "--root", work, path], FIXTURES.parent,
                    Path(work) / "readback.log", timeout=120)

        def test_audit_and_replay(self):
            with tempfile.TemporaryDirectory() as work:
                runs = [verify(SPEC, Path(work) / folder, extract(SOURCE)) for folder in ("one", "two")]
                for result in runs:
                    self.assertEqual(result["status"], "checked_under_model", result["diagnostics"])
                    self.assertEqual(result["correspondence"], "open")
                    self.assertEqual(len(result["theorem_types"]), 10)
                self.assertEqual(runs[0]["sha256"], runs[1]["sha256"])

    unittest.main()
