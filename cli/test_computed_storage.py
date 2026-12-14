"""Checked arithmetic feeding a stored record in ComputedStorage.rs."""
import copy
import os
from pathlib import Path
import unittest

from srbl_core import transition_report as tr
from srbl_core.storage_transition import UnsupportedTransition


@unittest.skipUnless(os.getenv("SRBL_COMPUTED_RUN"), "requires ComputedStorage.rs compiler capture")
class ComputedStorage(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = Path(os.environ["SRBL_COMPUTED_RUN"]).resolve()
        src = root / "src/lib.rs"
        cls.doc = tr.read(root / "capture/contract.llbc")
        line = next(i for i, text in enumerate(src.read_text().splitlines(), 1) if "pub fn deposit(" in text)
        cls.source = dict(file="src/lib.rs", source_sha256=tr.digest(src), line=line, end_line=line+3,
                          status="resolved")
        cls.model = tr.project(cls.doc, cls.source, "deposit")

    def change(self, edit):
        doc = copy.deepcopy(self.doc)
        fn = doc["translated"]["fun_decls"][self.model["declaration"]]
        stmts = fn["body"]["Structured"]["body"]["statements"]
        binary, = [s["kind"]["Assign"][1]["BinaryOp"] for s in stmts
                   if "Assign" in s["kind"] and "BinaryOp" in s["kind"]["Assign"][1]]
        edit(binary)
        return tr.project(doc, self.source, "deposit")

    def test_exact_operands(self):
        field = self.model["record_fields"][0]
        self.assertEqual(field["binary"], "Mul")
        self.assertEqual([(a["index"], a["source"]) for a in field["operands"]], [(2, "u64"), (0, "u32")])
        self.assertEqual((field["lower"], field["upper"]), (0, (2**64-1)*(2**32-1)))
        self.assertIn("arithmetic_exact_0", self.model["source"])

    def test_possible_overflow(self):
        # Both sides now originate in the u64 amount.
        with self.assertRaisesRegex(UnsupportedTransition, "possible checked i128 overflow"):
            self.change(lambda args: args.__setitem__(2, copy.deepcopy(args[1])))

    def test_changed_mode(self):
        with self.assertRaisesRegex(UnsupportedTransition, "unsupported arithmetic mode"):
            self.change(lambda args: args.__setitem__(0, {"Mul": "Wrapping"}))

    def test_signed_difference(self):
        field = self.change(lambda args: args.__setitem__(0, {"Sub": "Panic"}))["record_fields"][0]
        self.assertEqual((field["lower"], field["upper"]), (1-2**32, 2**64-1))
