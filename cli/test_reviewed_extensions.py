"""Conservative promotion and unchanged claim checks for extended projections."""
from copy import deepcopy
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from srbl_core import reviewed_extensions as ext, reviewed_workflow as workflow
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError, write_json


class Extensions(unittest.TestCase):
    def test_baseline_requires_same_source_plan_claim_proof_and_dependencies(self):
        check = dict(statement_sha256={"p": "type"}, inputs_sha256="inputs",
                     dependencies={"l": "digest"}, status="passed", replay="passed")
        receipt = dict(name="p", frozen=dict(sha256="claim"), check=check)
        data = dict(format="srbl-reviewed-projections-v1", source_run="root",
                    plan_sha256="plan", receipts=[receipt])
        with TemporaryDirectory() as work:
            folder = Path(work)
            write_json(folder / "reviewed.json", dict(data, sha256=fingerprint(data)))
            def compare(rows, root="root", plan="plan"):
                return workflow._compare_baseline(folder, {"sha256": root}, plan, rows)

            self.assertEqual(compare([receipt])["preserved"], 1)
            for key, changed in (("statement_sha256", {"p": "different"}), ("inputs_sha256", "different"),
                                 ("dependencies", {}), ("replay", "failed")):
                row = deepcopy(receipt)
                row["check"][key] = changed
                with self.assertRaises(CheckError):
                    compare([row])
            for args in (([],), ([receipt], "different"), ([receipt], "root", "different"),
                         ([dict(receipt, frozen={"sha256": "another"})],)):
                with self.assertRaises(CheckError):
                    compare(*args)

    def test_conditional_binder_cannot_promote(self):
        row = dict(translation="adapter_required", codec_translation=dict(status="conditional"))
        for scope in ("source", "model", "conditional"):
            issues = []
            with patch.object(ext, "import_module") as loader:
                loader.return_value.candidates.return_value = [dict(scope=scope)]
                choices = list(ext.candidates({}, "pool::get_config", {}, row, diagnostics=issues))
                self.assertEqual(bool(choices), scope == "conditional")
                self.assertEqual(bool(issues), scope != "conditional")
        self.assertEqual(ext._modules("pool::get_admin", dict(translation="translated")), ())
        # The unit and enum recoveries are retired: their targets translate natively.
        for target in ("pool-factory::deploy", "backstop::__constructor", "pool::accept_admin"):
            self.assertEqual(ext._modules(target, dict(translation="adapter_required")), ())

    def test_conditional_review_requires_exact_model(self):
        record = dict(ai_review={"status": "matched"}, hypothesis={"references": [0]})
        candidate = dict(scope="conditional", bindings={})
        self.assertFalse(workflow.mapped(record, candidate, {}))
        model = {k: None for k in ("statement", "scope", "assumptions", "coverage", "bindings")}
        candidate["bindings"]["frozen_model_sha256"] = "linked"
        with patch("srbl_core.reviewed_claims.models", return_value=[model]), \
             patch("srbl_core.reviewed_claims.freeze", return_value={"sha256": "linked"}):
            self.assertTrue(workflow.mapped(record, candidate, {}))
            candidate["bindings"]["frozen_model_sha256"] = "different"
            with self.assertRaises(CheckError):
                workflow.mapped(record, candidate, {})
