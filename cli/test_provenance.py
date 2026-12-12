"""Conservative source identity, independent of successful theorem checking."""

import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import provenance as impl
from srbl_core.extraction import lean_source_map


def function(ident, name, calls=(), *, local=True):
    return {"id": ident, "name": name, "path": "crate::" + name, "file": "src/lib.rs",
            "span": {"beg": {"line": 7, "col": 2}, "end": {"line": 9, "col": 3}},
            "body_available": local, "local": local, "public": True, "calls": list(calls),
            "unresolved_calls": 0, "lean_candidates": ["crate.Contract." + name],
            "contract_method": True}


class ProvenanceTests(unittest.TestCase):
    def setUp(self):
        self.native = [function(5, "__Contract__quote__invoke_raw", [8]), function(8, "quote", [9]),
                       function(9, "helper")]
        self.audit = [function(2, "quote", [3]), function(3, "helper")]

    def entry(self):
        return impl._entry("quote", self.native, self.audit, {"name": "quote"})

    def test_only_the_exported_computation_is_the_claim_subject(self):
        row = self.entry()
        self.assertEqual(row["kind"], "original")
        self.assertEqual(row["audit_calls"]["reachable"], [2, 3])
        data = {"obligations": [], "endpoints": {"quote": row}}
        self.assertEqual(impl.claim_obligations(data, ["quote"], ["crate.Contract.quote"]), [])
        self.assertIn("quote: no direct generated root reference",
                      impl.claim_obligations(data, ["quote"], ["crate.Contract.helper"]))
        self.assertIn("other: missing endpoint", impl.claim_obligations(data, ["other"], []))

    def test_ambiguous_dispatch_adapter_and_missing_graph_edges(self):
        self.native.append(function(10, "quote"))
        self.native[0]["calls"].append(10)
        self.audit.append(function(4, "quote"))
        self.audit[0]["calls"].append(42)
        row = self.entry()
        self.assertIsNone(row["root"])
        for issue in ("original: ambiguous root", "audit: ambiguous root", "audit: unresolved call"):
            self.assertIn(issue, row["obligations"])

    def test_opaque_dependency_and_adapter_have_explicit_obligations(self):
        self.audit[1] = function(3, "storage", local=False)
        row = self.entry()
        self.assertEqual(row["kind"], "adapted")
        self.assertIn("audit: opaque dependency crate::storage", row["obligations"])
        self.assertIn("adapted call graph", row["obligations"])
        self.audit[0]["span"]["beg"]["col"] += 1
        self.assertIn("stale or independent adapter root", self.entry()["obligations"])

    def test_stale_llbc_is_detected_even_when_manifest_did_not_change(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            llbc = folder / "contract.llbc"
            (folder / "lib.rs").write_text("new body")
            file = {"crate_name": "audit", "name": {"Local": "lib.rs"}, "contents": "old body", "id": 0}
            llbc.write_text(json.dumps({"has_errors": False, "translated": {
                "crate_name": "audit", "options": {}, "target_information": [], "trait_decls": [],
                "trait_impls": [], "fun_decls": [], "files": [file]}}))
            issues = []
            impl._llbc(llbc, folder, folder, {"crate": "audit", "source": "lib.rs"}, issues)
            self.assertIn("contract.llbc: missing or stale source lib.rs", issues)

    def test_missing_artifact_and_unavailable_package_are_visible(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work)
            config = {"contract": "contract/Cargo.toml", "audit": "audit/Cargo.toml", "module": "Audit",
                      "lean_modules": False, "lean": "lean", "wasm": "absent.wasm"}
            with patch.object(impl, "_package", side_effect=ValueError("ambiguous package")):
                data = impl.write_provenance(folder, folder, config, {"tools": {}, "endpoints": ["quote"]}, folder)
            self.assertEqual(json.loads((folder / "provenance.json").read_text()), data)
            for name in ("contract.wasm", "contract.llbc", "Audit/Funs.lean", "Audit/Types.lean"):
                self.assertIn("missing artifact " + name, data["obligations"])
            self.assertIsNone(data["endpoints"]["quote"]["root"])

    def test_same_line_helpers_are_separated_by_the_full_source_span(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "Funs.lean"
            path.write_text("namespace test\n    Source: 'lib.rs', lines 3:2-3:4\ndef helper\n"
                            "    Source: 'lib.rs', lines 3:5-3:9\ndef\n  Contract.quote\n")
            self.assertEqual(lean_source_map(path, full_span=True), {
                ("lib.rs", 3, 2, 3, 4): ["test.helper"],
                ("lib.rs", 3, 5, 3, 9): ["test.Contract.quote"]})


if __name__ == "__main__":
    unittest.main()
