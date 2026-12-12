"""Only exact, unambiguous scalar signatures can enter the technical check."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.execution import CheckError
from srbl_core.scalar import counterexample, recognize, template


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

    def test_rounded_fee(self):
        abi = self.entry["abi"]
        abi.update(inputs=[dict(type="u32", name=n) for n in ("amount", "rate")],
                   outputs=[{"tuple": {"value_types": ["u32", "u32"]}}])
        for operation in ("fee-floor-2", "fee-ceiling-4294967295", "fee-floor-10000"):
            args = self.inputs(operation)
            self.assertEqual(recognize(*args)["shape"], f"u32_{operation}_v1")
            abi["inputs"].reverse()
            self.assertIsNone(recognize(*args))
            abi["inputs"].reverse()
            original = self.file.read_text()
            for before, after in (("charged.val =", "net.val ="), ("rate.val ≤", "rate.val <"),
                                  ("net.val + charged.val", "amount.val")):
                self.file.write_text(original.replace(before, after))
                self.assertIsNone(recognize(*args))
        for bad in ("floor-1", "floor-0", "ceiling-4294967296", "floor-02", "nearest-10"):
            with self.assertRaises(CheckError):
                self.inputs("fee-" + bad)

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

    def test_unlocked_is_only_a_refutation_candidate(self):
        manifest, goals, signature, provenance = self.inputs("max")
        del manifest["statement_lock"]
        self.assertIsNone(recognize(manifest, goals, signature, provenance))
        audit = recognize(manifest, goals, signature, provenance, require_lock=False)
        self.assertEqual(audit["computation"], self.root)
        signature.write_text(signature.read_text().replace("max x.val", "min x.val"))
        self.assertIsNone(recognize(manifest, goals, signature, provenance, require_lock=False))

    def test_missing_audit_cannot_confirm_witness(self):
        out = self.file.parent
        _, goal, signature, _ = template("Capacity", "cargo.Lift.load", "load", "min", "spec")
        with patch("srbl_core.scalar.run") as run:
            (out / "counterexample.log").write_text("no theorem type\n")
            with self.assertRaisesRegex(CheckError, "theorem types"):
                counterexample("Capacity", {"computation": "cargo.Lift.load"}, goal, out, out)
            run.assert_called_once()
        source = (out / "Counterexample.lean").read_text()
        self.assertTrue(source.startswith(signature))
        self.assertIn("theorem ScalarRule.refuted : ¬ ScalarRule.exact", source)
        self.assertIn("have computed : cargo.Lift.load ()", source)
