"""Portable controls for the budget proof boundary."""
import json
from pathlib import Path
import tempfile
import unittest

from check import ROOT, annotate, mir_hash, pins, statements, verify


class Boundary(unittest.TestCase):
    def test_pins(self):
        locked = pins()
        verify(ROOT, locked["sources"])
        self.assertIn("HostBudgetProof.debit_and_limit", locked["statements"])
        self.assertIn("ChargeTrace.many", locked["statements"])
        self.assertEqual(len(locked["statements"]), 12)

    def test_annotation(self):
        self.assertEqual(annotate("  let over_limit ← expr"), "  let over_limit : Bool ← expr")
        for code in ("let b ← expr", "let over_limit ← a\nlet over_limit ← b"):
            with self.assertRaises(ValueError):
                annotate(code)

    def test_changed_dimension(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            (folder / "dimension.rs").write_text("fn debit() {}")
            with self.assertRaisesRegex(ValueError, "changed input dimension.rs"):
                verify(folder, {"dimension.rs": pins()["crate"]["dimension.rs"]})

    def test_paths_only(self):
        def sample(path, body):
            return dict(translated=dict(options=dict(dest_dir=path, dest_file=path + "/contract.llbc"),
                                        fun_decls=[dict(body=body)]))
        self.assertEqual(mir_hash(sample("one", "a")), mir_hash(sample("two", "a")))
        self.assertNotEqual(mir_hash(sample("one", "a")), mir_hash(sample("one", "b")))

    def test_duplicate_theorem(self):
        line = "SRBL_THEOREM_TYPE " + json.dumps(dict(name="a", type="x")) + "\n"
        with self.assertRaisesRegex(ValueError, "duplicate theorem"):
            statements(line * 2)


if __name__ == "__main__":
    unittest.main()
