"""Approval policy over synthetic decisions. No project approval is produced."""

import hashlib
import json
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError, digest, write_json
from srbl_core.review import assess_review, build_review


class ReviewTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.run_dir = root = Path(tmp.name)
        self.model = root / "Helper.lean"
        self.model.write_text("def helper := 1")
        self.signature = root / "Signature.lean"
        self.signature.write_text("def rule : Prop := helper = 1")
        art = str(root / ".lake/build/lib/lean/Helper.olean")
        (root / "lean-imports.log").write_text(json.dumps({"importArts": {"Helper": [[art]]}}))
        sig_art = str(root / ".lake/build/lib/lean/Signature.olean")
        (root / "signature-imports.log").write_text(json.dumps({"importArts": {"Signature": [[sig_art]]}}))
        (root / "signatures.log").write_text('SRBL_THEOREM_TYPE {"name":"rule","type":"expr"}')
        self.type_digest = hashlib.sha256(b"expr").hexdigest()
        write_json(root / "report.json", {"version": 1, "status": "passed", "wasm_sha256": "wasm"})
        self.goals = {"package": "fixture", "goals": [{"id": "test", "kind": "rule", "endpoints": ["f"],
                                                       "requires": ["model"]}]}
        self.evidence = {
            "format": "srbl-evidence-v1", "wasm_sha256": "wasm", "models": {"Model": "body"},
            "assumptions": [], "statement_lock": {"rule": self.type_digest}, "theorems": {"rule": {"type": "helper = 1"}},
            "properties": {"test": {"kind": "rule", "endpoints": ["f"], "theorem": "rule"}},
            "review": {"inputs": {"proof": "first"}},
        }
        self.provenance = {"format": "srbl-provenance-v1", "wasm_sha256": "wasm", "package": "fixture",
                           "packages": {}, "tools": {"charon": "pin"}, "fingerprint": "build",
                           "endpoints": {"f": {"kind": "original", "root": "f", "obligations": []}},
                           "obligations": []}
        self.path = root / "fixture.json"
        self.decision = dict(self.draft(), author="alice", reviewer="bob", decision="approved",
                             rationale="Fixture uses the stated inputs and checks the requested observation.")
        write_json(self.path, self.decision)

    def draft(self):
        write_json(self.run_dir / "evidence.json", self.evidence)
        write_json(self.run_dir / "provenance.json", self.provenance)
        return build_review(self.run_dir, self.goals, self.signature)

    def assess(self):
        return assess_review(self.draft(), self.path, expected_digest=digest(self.path))

    def test_external_pin_and_independent_decision(self):
        self.assertEqual(self.assess()["status"], "accepted")
        self.assertEqual(assess_review(self.draft(), self.path)["status"], "required")
        self.assertEqual(assess_review(self.draft(), None)["status"], "required")
        old = digest(self.path)
        for changes in ({"reviewer": " Alice "}, {"reviewer": ""}, {"decision": "pending"}, {"rationale": "TODO"}):
            write_json(self.path, {**self.decision, **changes})
            self.assertEqual(self.assess()["status"], "required")
        self.assertEqual(assess_review(self.draft(), self.path, expected_digest=old)["changed"], ["review"])

    def test_transitive_body_and_model_changes_leave_statement_fixed(self):
        self.model.write_text("def helper := 2")
        self.evidence["models"]["Model"] = "replacement"
        result = self.assess()
        self.assertEqual(result["status"], "changed")
        self.assertEqual(result["changed"], ["import/Helper", "model/Model"])
        self.assertEqual(result["diff"]["model/Model"], {"old": "body", "new": "replacement"})

    def test_proof_edit_never_rewrites_the_statement_or_decision(self):
        before = digest(self.path)
        self.evidence["review"]["inputs"]["proof"] = "second"
        self.assertEqual(self.assess()["changed"], ["proof"])
        self.assertEqual(digest(self.path), before)
        self.assertEqual(self.draft()["inputs"]["statement/rule"], self.type_digest)

    def test_explanation_does_not_replace_missing_inputs(self):
        self.evidence["theorems"].clear()
        self.model.unlink()
        self.signature = None
        write_json(self.path, {**self.decision, **{k: self.draft()[k] for k in ("missing", "subject", "inputs")}})
        result = self.assess()
        self.assertEqual(result["status"], "required")
        self.assertIn("rule: checked statement lock required", result["missing"])
        self.assertIn("independent signature required", result["missing"])
        self.assertIn("imported model sources unavailable", result["missing"])

    def test_scope_and_build_are_immutable(self):
        self.goals["goals"][0]["requires"].append("wasm_export")
        self.signature.write_text("def rule : Prop := True")
        self.evidence["assumptions"].append("new")
        self.provenance.update(fingerprint="new", tools={"charon": "changed"})
        self.assertEqual(self.assess()["changed"], ["build", "goals", "signature/import/Signature",
                                                    "signature_imports", "signatures", "subject", "tool/charon"])

    def test_additional_scope_and_signature_mismatch(self):
        self.draft()
        request = build_review(self.run_dir, self.goals, self.signature, required=["wasm_export"])
        self.assertIn("required", assess_review(request, self.path)["changed"])
        (self.run_dir / "signatures.log").write_text('SRBL_THEOREM_TYPE {"name":"rule","type":"other"}')
        self.assertIn("signature differs from checked statement", self.assess()["missing"])
        self.assertIn("signature/rule", self.assess()["changed"])

    def test_invalid_or_duplicate_fields(self):
        self.path.write_text('{"reviewer":"a","reviewer":"b"}')
        with self.assertRaises(CheckError):
            self.assess()
        write_json(self.path, dict(self.decision, override=True))
        with self.assertRaises(CheckError):
            self.assess()


if __name__ == "__main__":
    unittest.main()
