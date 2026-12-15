"""Chained invocation proofs for the directly interpreted address setter."""
import os
from pathlib import Path
import tempfile
import unittest

from srbl_core.address_slot import proof
from srbl_core.execution import CheckError, run
from srbl_core.lean import statement_hashes


ROOT = Path(__file__).resolve().parents[2]
SETTER = """def Registry.save (e : Unit) (k : Address) (n : UInt32) : Result Unit := do
  soroban_sdk.address.Address.require_auth k
  let st ← soroban_sdk.env.Env.storage e
  let store ← soroban_sdk.storage.Storage.persistent st
  soroban_sdk.storage.Persistent.set store () () k n
"""
READER = """def Registry.read (e : Unit) (k : Address) : Result UInt32 := do
  let o ← soroban_sdk.storage.Persistent.get () () () () k
  ok (o.getD 0)
"""


def generate(source=SETTER):
    return proof(source, "sample.Registry.save", {"operation": "write"})


class AddressHistoryTests(unittest.TestCase):
    def test_histories_use_the_selected_definition(self):
        program, names = generate(READER + SETTER)
        self.assertIn(SETTER, program)
        self.assertIn("match Registry.save () x.key x.value x.auth s with", program)
        self.assertNotIn("Registry.read", program)
        self.assertEqual(set(names), {"AddressSlot." + name for name in (
            "transition", "committed", "denied", "history_frame", "history_readback", "history_induction")})
        for name in names:
            self.assertIn("#audit_local_soroban_theorem " + name, program)
            self.assertIn("#emit_soroban_theorem_type " + name, program)

    def test_reader_and_ambiguous_definitions(self):
        program, names = proof(READER + SETTER, "sample.Registry.read", {"operation": "read"})
        self.assertEqual(names, ["AddressSlot.lookup"])
        self.assertNotIn("Invocation", program)
        for malformed in (READER, SETTER + SETTER):
            with self.assertRaises(CheckError):
                generate(malformed)

    @unittest.skipUnless(os.environ.get("SRBL_E2E") == "1", "requires built Lean dependencies")
    def test_lean_repeated_and_denied_writes(self):
        program, names = generate()
        example = """
namespace AddressSlot
open SorobanLean.Host.StrKey
example (s : Ledger) (k j : Address) (distinct : k ≠ j) :
    ([⟨fun _ => true, k, 1⟩, ⟨fun _ => true, k, 2⟩,
      ⟨fun _ => false, k, 3⟩, ⟨fun _ => true, j, 4⟩] : List Invocation).foldl attempt s k = some 2 := by
  rw [history_readback]
  simp [distinct]
end AddressSlot
#assert_module_standard_axioms
"""
        with tempfile.TemporaryDirectory() as tmp:
            src, log = Path(tmp) / "History.lean", Path(tmp) / "lean.log"
            src.write_text(program + example)
            run(["lake", "env", "lean", "--root", tmp, src], ROOT, log, timeout=90)
            expected = statement_hashes(log, names)
            # Ensure no compiler-generated identifiers tie the types to a module name.
            second = Path(tmp) / "Replay.lean"
            second.write_text(src.read_text())
            run(["lake", "env", "lean", "--root", tmp, second], ROOT, log, timeout=90)
            self.assertEqual(statement_hashes(log, names), expected)
            src.write_text(generate(SETTER.replace("store () () k n", "store () () k 0"))[0])
            with self.assertRaises(CheckError):
                run(["lake", "env", "lean", "--root", tmp, src], ROOT, log, timeout=90)
            self.assertIn("unsolved goals", log.read_text())
