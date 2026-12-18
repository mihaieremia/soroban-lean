"""Conservative promotion and unchanged claim checks for extended projections."""
from copy import deepcopy
import json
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

    def test_conditional_candidates_synthesize_uniformly_and_never_promote(self):
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            mod_dir = root / "EndpointScan"
            mod_dir.mkdir(parents=True)
            (mod_dir / "TypesExternal_Template.lean").write_text("axiom ExtEnv : Type\n")
            (mod_dir / "Types.lean").write_text("namespace vault\nend vault\n")
            (mod_dir / "FunsExternal_Template.lean").write_text(
                "open Aeneas\naxiom read_cfg (e : ExtEnv) : Result Std.U32\n"
            )
            (mod_dir / "Funs.lean").write_text(
                "namespace vault\n"
                "/-- [vault::get_config] -/\n"
                "def get_config (e : ExtEnv) : Result Std.U32 := read_cfg e\n"
                "end vault\n"
            )
            (root / "contract.llbc").write_text(json.dumps({"translated": {"functions": []}}))

            endpoint = dict(
                translation="adapter_required",
                codec_translation=dict(status="conditional"),
                closure=dict(root=dict(path="vault::get_config")),
            )
            scan = {
                "packages": {
                    "vault": {
                        "attempts": [
                            {
                                "endpoint": "get_config",
                                "mode": "codec",
                                "status": "generated",
                                "lean": str(mod_dir / "Funs.lean"),
                            }
                        ]
                    }
                }
            }
            issues = []
            with patch("srbl_core.diverging_calls.attach", return_value=None):
                choices = list(ext.candidates(scan, "vault::get_config", {}, endpoint, diagnostics=issues))
            self.assertEqual(len(choices), 1)
            self.assertEqual(choices[0]["scope"], "conditional")
            self.assertEqual(issues, [])

            # Native-translated endpoints do not emit conditional extensions.
            self.assertEqual(
                list(ext.candidates(scan, "vault::get_admin", {}, dict(translation="translated"))),
                [],
            )

            # Broken module artifacts record a diagnostic and fail closed.
            (mod_dir / "TypesExternal_Template.lean").write_text("axiom Broken : UnsupportedSort\n")
            err_issues = []
            choices_err = list(ext.candidates(scan, "vault::get_config", {}, endpoint, diagnostics=err_issues))
            self.assertEqual(choices_err, [])
            self.assertEqual(len(err_issues), 1)
            self.assertIn("aeneas_module", err_issues[0])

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
