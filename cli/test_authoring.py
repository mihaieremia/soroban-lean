"""Portable controls for the local proof search and extraction bindings."""
from argparse import Namespace
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.agents import derive_template, prove
from srbl_core.authoring import method_roots, statements
from srbl_core.execution import CheckError


class AuthoringTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.inventory = Path(tmp.name) / "rust-inventory.json"
        self.signatures = self.inventory.with_name("Signatures.lean")
        self.entry = dict(name="cap", local=True, public=True, body_available=True, lean_candidates=["Quota.cap"])
        self.inventory.write_text(json.dumps([self.entry]))
        self.prop = dict(kind="rule", theorem="QuotaLaw.stable", endpoints=["cap"])
        self.signatures.write_text("import Contract\ndef QuotaLaw.stable : Prop :=\n  ∀ x, Quota.cap x = x\n")

    def test_exact_target(self):
        template, strategies = derive_template(self.prop, self.signatures, self.inventory)
        self.assertIn("theorem QuotaLaw.stable :\n  ∀ x, Quota.cap x = x := by", template)
        self.assertEqual(template.count("srbl_hole"), 1)
        self.assertEqual(len(strategies), 5)
        self.assertTrue(all("unfold «Quota».«cap»" in attempt for attempt in strategies))

    def test_unavailable_or_ambiguous_roots(self):
        for rows in ([], [self.entry] * 2, [dict(self.entry, local=False)], [dict(self.entry, public=False)],
                     [dict(self.entry, body_available=False)], [dict(self.entry, lean_candidates=["Q.a", "Q.b"])],
                     [dict(self.entry, lean_candidates=["Q.a\n#check Bool"])]):
            self.inventory.write_text(json.dumps(rows))
            with self.assertRaises(CheckError):
                method_roots(self.inventory, ["cap"])

    def test_other_statement_or_invariant_requires_template(self):
        for prop in (dict(self.prop, kind="invariant"), dict(self.prop, theorem="QuotaLaw.other")):
            with self.assertRaises(CheckError):
                derive_template(prop, self.signatures, self.inventory)

    @patch("srbl_core.agents.provider_complete")
    def test_auto_excludes_providers_and_external_candidates(self, provider):
        for remote, candidates in (("codex", []), (None, [self.signatures])):
            with self.assertRaisesRegex(CheckError, "exactly one"):
                prove(Namespace(auto=True, provider=remote, candidate=candidates))
        provider.assert_not_called()

    def test_formal_binding_needs_all_inputs(self):
        with self.assertRaisesRegex(CheckError, "--formal-goals"):
            statements(Namespace(inventory=self.inventory, formal_goals=None, signatures=self.signatures))
