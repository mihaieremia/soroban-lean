"""Fixed proposition and induction controls for user-defined storage predicates."""
import copy
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import storage_invariants as storage
from srbl_core.execution import CheckError, write_json
from srbl_core.pipeline import read
from srbl_core.storage_effects import extract


FIXTURES = Path(__file__).resolve().parents[2] / "tests"
SPEC = FIXTURES / "storage-invariants/individual-bound.json"
EFFECTS = extract((FIXTURES / "workflow/accounting.rs").read_text())


class CustomStorageTests(unittest.TestCase):
    def setUp(self):
        self.spec = read(SPEC)

    def test_signatures_are_independent(self):
        signatures, targets = storage.compile_invariant(self.spec, signatures=True)
        other = copy.deepcopy(self.spec)
        other["proofs"]["withdraw"] = "exact False.elim impossible"
        self.assertEqual((signatures, targets), storage.compile_invariant(other, signatures=True))
        self.assertNotEqual(storage.compile_invariant(self.spec), storage.compile_invariant(other))
        self.assertNotIn("splitSum", signatures)
        self.assertEqual(len(targets), 5)
        for name in targets:
            self.assertIn("def " + name.split(".")[1] + " : Prop", signatures)
        self.assertIn("∀ (s : State), Reachable s →", signatures)
        self.assertIn(self.spec["predicate"]["lean"], signatures)

    def test_exact_endpoint_coverage(self):
        for name in [*self.spec["initializers"], *self.spec["transitions"]]:
            other = copy.deepcopy(self.spec)
            del other["proofs"][name]
            with self.subTest(name=name), self.assertRaises(CheckError):
                storage.compile_invariant(other)
        self.spec["proofs"]["extra"] = "trivial"
        with self.assertRaises(CheckError):
            storage.compile_invariant(self.spec)

    def test_malformed_claims_and_holes(self):
        for expr in ("True", "s = s\n#check s", "s = s --", "by sorry"):
            with self.subTest(expr=expr), self.assertRaises(CheckError):
                storage.compile_invariant(dict(self.spec, predicate={"lean": expr}))
        for tactic in ("", "sorry", "exact sorryAx _ false", "admit", "axiom post : False"):
            with self.subTest(tactic=tactic), self.assertRaises(CheckError):
                self.spec["proofs"]["initialize"] = tactic
                storage.compile_invariant(self.spec)
        with self.assertRaises(CheckError):
            storage.compile_invariant(dict(read(SPEC.with_name("shares.json")), proofs={}))


if __name__ == "__main__":
    class LeanTests(unittest.TestCase):
        def setUp(self):
            scratch = tempfile.TemporaryDirectory()
            self.addCleanup(scratch.cleanup)
            self.root = Path(scratch.name)

        def test_audited_hashes(self):
            report = storage.verify(SPEC, self.root / "proof", EFFECTS)
            self.assertEqual(report["status"], "checked_under_model", report["diagnostics"])
            self.assertEqual(report["correspondence"], "open")
            self.assertEqual(len(report["theorem_types"]), 15)
            self.assertEqual(len(report["expected_types"]), 5)
            for name, pin in report["expected_types"].items():
                self.assertEqual(report["theorem_types"][name], pin)

        def test_false_claim_is_unproved(self):
            doc = read(SPEC)
            doc["predicate"]["lean"] = "s.field_totalShares > 0"
            doc["proofs"] = {key: "omega" for key in doc["proofs"]}
            path = self.root / "false.json"
            write_json(path, doc)
            result = storage.verify(path, self.root / "run", EFFECTS)
            self.assertNotIn("sha256", result)
            self.assertIn("lean.log", result["diagnostics"][0])
            self.assertIn("omega", (self.root / "run/lean.log").read_text())

        def test_changed_theorem_type_is_rejected(self):
            compile_original = storage.compile_invariant

            def changed(doc, *, signatures=False):
                source, names = compile_original(doc, signatures=signatures)
                if not signatures:
                    before, rest = source.split("theorem custom_reachable : ")
                    source = before + "theorem custom_reachable : True := by trivial\n\nend StorageModel"
                    source += rest.split("end StorageModel")[1]
                return source, names

            with patch.object(storage, "compile_invariant", side_effect=changed):
                report = storage.verify(SPEC, self.root / "run", EFFECTS)
            self.assertNotIn("sha256", report)
            self.assertIn("theorem type changed", report["diagnostics"][0])

    unittest.main()
