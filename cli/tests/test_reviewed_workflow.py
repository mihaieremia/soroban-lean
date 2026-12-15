"""Offline-only checks for the reviewed projection driver."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from srbl_core import hybrid, obligations, reviewed_claims, reviewed_workflow as workflow
from srbl_core.execution import CheckError, write_json


class Workflow(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.plan = obligations._seal(dict(obligations=[]))
        write_json(self.root / "plan.json", self.plan)

    def test_supplement_needs_cached_responses(self):
        with self.assertRaisesRegex(CheckError, "missing supplemental"):
            workflow._plan(self.root, {}, self.root)
        self.assertEqual(workflow._plan(self.root, {}, None), (self.root / "plan.json", self.plan))

    def test_old_evidence_needs_fresh_extraction(self):
        with patch.object(hybrid, "_receipt", return_value={"artifacts": {}}):
            with self.assertRaisesRegex(CheckError, "pinned repository evidence"):
                workflow._inventory(self.root, self.root, None)

    def test_unmatched_review_cannot_supply_intent(self):
        candidate = dict(statement="a = b", assumptions=["model"], scope="source",
                         coverage="test", prelude="def a := 1", bindings={})
        record = dict(ai_review=dict(status="open"), hypothesis={"hypothesis": "test"})
        with patch.object(reviewed_claims, "freeze_source") as independent:
            workflow._freeze("example::f", {}, record, candidate)
            independent.assert_called_once()
            self.assertIn("prelude_sha256", independent.call_args.kwargs["bindings"])
        with self.assertRaisesRegex(CheckError, "different Lean prelude"):
            workflow._freeze("example::f", {}, record, dict(candidate, bindings={"prelude_sha256": "0"*64}))

    def test_changed_frozen_statement_cannot_reach_lean(self):
        write_json(self.root / "frozen.json", dict(statement="True"))
        target, receipt, diagnostic = workflow._prove(self.root, ("p::f", self.root,
                                                      dict(statement="False"), dict(name="test")))
        self.assertEqual(target, "p::f")
        self.assertIsNone(receipt)
        self.assertIn("frozen proposition changed", diagnostic)

    def test_different_review_at_same_method_has_no_review_credit(self):
        record = dict(ai_review=dict(status="matched"), entrypoints=["contracts::get_controller"],
                      hypothesis=dict(hypothesis="An unrelated property.", references=[0]))
        self.assertFalse(workflow.mapped(record, {"scope": "source"}))
