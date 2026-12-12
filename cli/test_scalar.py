"""Only exact, unambiguous scalar signatures can enter the technical check."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError
from srbl_core.scalar import recognize, template


class ScalarTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.file = Path(tmp.name) / "Signatures.lean"
        self.root = "quota.Quota.allowed"
        self.entry = dict(kind="original", root=self.root, abi=dict(
            name="allowed", inputs=[dict(type="u32"), dict(type="u32")], outputs=["u32"]))
        self.provenance = dict(endpoints=dict(allowed=self.entry))

    def inputs(self, operation):
        prop, goal, signature, _ = template("Quota", self.root, "allowed", operation, "policy.md")
        self.file.write_text(signature)
        return (dict(properties=[prop], module="Quota", statement_lock="lock.json"),
                dict(goals=[goal]), self.file, self.provenance)

    def test_exact(self):
        for op in ("min", "max"):
            args = self.inputs(op)
            self.assertEqual(recognize(*args)["shape"], f"u32_{op}_v1")
            original = self.file.read_text()
            for before, after in (("x y :", "y x :"), ("result.val", "x.val"), ("∀", "False → ∀"),
                                  ("Unit", "Empty"), (self.root, "other.allowed")):
                self.file.write_text(original.replace(before, after))
                self.assertIsNone(recognize(*args))

    def test_subject(self):
        for path, replacement in (((0, "statement_lock"), None), ((0, "properties", 0, "theorem"), "Other"),
                                  ((1, "goals", 0, "statement"), "Unrelated"),
                                  ((3, "endpoints", "allowed", "kind"), "adapted"),
                                  ((3, "endpoints", "allowed", "abi", "outputs"), ["i32"]),
                                  ((3, "endpoints", "allowed", "abi", "inputs"), [dict(type="u32")])):
            args = deepcopy(self.inputs("min"))
            target = args
            for key in path[:-1]:
                target = target[key]
            target[path[-1]] = replacement
            self.assertIsNone(recognize(*args))

    def test_wrong_root(self):
        with self.assertRaises(CheckError):
            template("Quota", self.root, "limit", "min", "policy.md")
