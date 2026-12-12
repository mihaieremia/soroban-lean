"""Offline compatibility fixtures for evidence and reviewed inputs."""

from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from srbl_core.evidence import emit_evidence, review_issues
from srbl_core.execution import CheckError, write_json
from srbl_core.verify import verify


class EvidenceTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.review = self.root / "review.json"
        self.theorem = "Proof.ok"
        self.manifest = {"audit": "Cargo.toml", "contract": "Cargo.toml", "wasm_test": "regression",
                         "properties": [{"kind": "rule", "id": "fee", "theorem": self.theorem,
                                         "endpoints": ["split"]}]}
        self.report = {"source": None, "manifest_sha256": "m", "proof_sha256": "p", "wasm_sha256": "w",
                       "tools": {}, "assumptions": ["sdk correspondence"], "endpoints": ["split"],
                       "theorem_type_sha256": {self.theorem: "type"}, "invariants": {}, "unmapped_endpoints": [],
                       "lean_inputs_sha256": {"TypesExternal.lean": "binding"}}
        (self.root / "Cargo.toml").touch()
        (self.root / "lean-proof.log").write_text('SRBL_PROVENANCE ' + json.dumps(
            {"name": self.theorem, "type": "∀ n, ...", "helpers": ["Proof.run"], "references": ["App.core"]}))
        self.model = self.root / "SorobanLean.lean"
        self.model.write_text("def exampleValue := 1")
        artifact = self.root / ".lake/build/lib/lean/SorobanLean.olean"
        (self.root / "lean-imports.log").write_text(json.dumps({"importArts": {"SorobanLean": [[str(artifact)]]}}))
        fn = {"local": True, "public": True, "file": "lib.rs", "line": 7, "unresolved_calls": 0}
        write_json(self.root / "rust-inventory.json", [
            dict(fn, id=1, name="split", path="app::split", body_available=True, calls=[2], lean_candidates=["App.split"]),
            dict(fn, id=2, name="core", path="app::core", body_available=True, calls=[3], lean_candidates=["App.core"]),
            dict(fn, id=3, name="ext", path="sdk::ext", body_available=False, calls=[], lean_candidates=[])])
        self.path = self.root / "evidence.json"

    def emit(self, review=None):
        emit_evidence(self.root, self.root, self.manifest, self.report, [self.theorem], review)
        return json.loads(self.path.read_text())

    def test_helper_links_review_and_stale_inputs(self):
        evidence = self.emit()
        self.assertEqual(evidence["properties"]["fee"]["links"]["split"], ["App.core"])
        self.assertEqual(evidence["endpoints"]["split"]["opaque"], ["sdk::ext"])
        draft = evidence["review"]
        write_json(self.review, draft)
        with self.assertRaisesRegex(CheckError, "review rejected"):
            self.emit(self.review)
        updated = deepcopy(draft)
        updated["reviewer"] = "Example Reviewer"
        updated["properties"]["fee"] = {"correspondence": "Public method uses core",
                                         "witness": {"not_required": "The theorem is unconditional"}}
        updated["obligations"] = {k: "SDK operation modeled" for k in draft["obligations"]}
        write_json(self.review, updated)
        self.assertEqual(self.emit(self.review)["status"], "reviewed")
        self.model.write_text("def exampleValue := 2")
        self.report["lean_inputs_sha256"]["TypesExternal.lean"] = "other"
        self.report["assumptions"].append("new")
        with self.assertRaisesRegex(CheckError, "review rejected"):
            self.emit(self.review)
        stale = json.loads(self.path.read_text())
        self.assertEqual(stale["changed"], ["assumptions", "binding/TypesExternal.lean", "models"])
        self.assertEqual(json.loads(self.review.read_text()), updated)

    def test_unknown_witness_and_missing_obligation(self):
        draft = self.emit()["review"]
        reviewed = deepcopy(draft)
        reviewed["obligations"] = {}
        prop = reviewed["properties"]["fee"]
        prop["witness"] = {"theorem": "Unknown"}
        _, gaps = review_issues(draft, reviewed, [self.theorem])
        self.assertIn("obligations set changed", gaps)
        self.assertTrue(any("witness" in g for g in gaps))

    def test_strict_verification_requires_statement_lock(self):
        source = Path(__file__).resolve().parents[1] / "examples/fee-split/srbl.json"
        manifest = json.loads(source.read_text())
        del manifest["statement_lock"]
        write_json(self.root / "srbl.json", manifest)
        report = verify(self.root / "srbl.json", self.root / "out", review=self.review)
        self.assertIn("requires a statement_lock", report["error"])
        self.assertEqual(report["stages"], [])
