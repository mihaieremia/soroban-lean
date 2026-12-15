"""Portable controls for diagnostic-scoped conversion-boundary translations."""
from copy import deepcopy
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import scan
from srbl_core.execution import CheckError, digest


def function(i, path, *, local=True, body=True, calls=(), candidates=()):
    return dict(id=i, name=path.split("::")[-1], path=path, local=local,
                file="src/methods.rs", line=i, span=dict(beg=dict(line=i, col=4), end=dict(line=i+1, col=5)),
                body_available=body, calls=list(calls), unresolved_calls=0, lean_candidates=list(candidates))


class CodecTranslation(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.folder = Path(tmp.name)
        self.original = [function(1, "sample::__read::invoke_raw", calls=[2]),
                         function(2, "sample::read")]
        self.functions = [dict(self.original[1], id=7, calls=[8], lean_candidates=["sample.Book.read"]),
                          function(8, "sdk::get", body=False, local=False),
                          function(9, "sample::try_from_val", body=False)]

    def test_scoped_translation_is_never_native_proof_credit(self):
        row = dict(name="read", evidence=[], status="adapter_required")
        report = dict(attempts=[])
        compat = dict(package="ethnum", file="src/error.rs", path="/temporary/path")
        attempt = dict(status="generated", mode="codec", lean="EndpointScan/Funs.lean")
        with patch.object(scan, "scan_extract", return_value=(attempt, [])) as extract, \
                patch.object(scan, "link_sources", return_value=self.functions):
            scan._retry_codec(report, row, self.original, self.folder, self.folder / "result", 120,
                              ["--locked"], "sample::read", ["sample::other"], compat)
        self.assertEqual(extract.call_args.kwargs["opaque"],
                         ["sample::other", scan.CODEC_SELECTOR, *scan.EVENT_SELECTORS])
        self.assertEqual(report["attempts"][0]["opaque_events"], list(scan.EVENT_SELECTORS))
        self.assertEqual((row["status"], row["evidence"]), ("adapter_required", []))
        evidence = row["codec_translation"]
        self.assertEqual((evidence["status"], evidence["proof"]), ("conditional", "open"))
        self.assertEqual(evidence["opaque_callees"], ["sdk::get"])
        self.assertEqual(evidence["dispatcher"], "sample::__read::invoke_raw")
        self.assertEqual(len(evidence["conversions"]), 1)
        self.assertNotIn("path", evidence["compatibility"])
        self.assertNotIn("llbc_rewrite", evidence)
        self.assertNotIn("opaque_events", evidence)
        self.assertNotIn(scan.EVENT_ASSUMPTION, evidence["assumptions"])
        # Codec evidence from a rewritten LLBC states the diverging-call assumption.
        row = dict(name="read", evidence=[], status="adapter_required")
        rewritten = dict(attempt, llbc_rewrite=dict(name="terminate_diverging_calls", charon_llbc_sha256="a" * 64,
                                                    rewritten_llbc_sha256="b" * 64, calls=[]))
        with patch.object(scan, "scan_extract", return_value=(rewritten, [])), \
                patch.object(scan, "link_sources", return_value=self.functions):
            scan._retry_codec(dict(attempts=[]), row, self.original, self.folder, self.folder / "again", 120,
                              ["--locked"], "sample::read", ["sample::other"], None)
        self.assertIn(scan.diverging_calls.ASSUMPTION, row["codec_translation"]["assumptions"])
        self.assertEqual(row["codec_translation"]["llbc_rewrite"]["charon_llbc_sha256"], "a" * 64)
        self.assertEqual(report["attempts"][0]["compatibility"], compat)

    def test_identity_requires_exact_dispatch_binding_and_unique_lean_definition(self):
        for changed in [dict(file="src/other.rs"), dict(span=self.original[0]["span"]),
                        dict(lean_candidates=["other"]), dict(lean_candidates=["a.read", "b.read"]),
                        dict(local=False), dict(body_available=False), dict(calls=[12])]:
            with self.subTest(changed=changed), self.assertRaises(CheckError):
                fs = deepcopy(self.functions)
                fs[0].update(changed)
                scan._codec_evidence(self.original, fs, "read")
        for fs in (self.functions[:-1], self.functions + [self.functions[0]]):
            with self.assertRaises(CheckError):
                scan._codec_evidence(self.original, fs, "read")
        with self.assertRaises(CheckError):
            scan._codec_evidence([dict(self.original[0], calls=[]), self.original[1]], self.functions, "read")

    def test_opaque_event_encodings_are_stated(self):
        row = dict(name="read", evidence=[], status="adapter_required")
        attempt = dict(status="generated", mode="codec", lean="EndpointScan/Funs.lean")
        functions = [*self.functions, function(10, "sample::events::topics", body=False),
                     function(11, "sample::events::data", body=False)]
        with patch.object(scan, "scan_extract", return_value=(attempt, [])), \
                patch.object(scan, "link_sources", return_value=functions):
            scan._retry_codec(dict(attempts=[]), row, self.original, self.folder, self.folder / "events", 120,
                              ["--locked"], "sample::read", [], None)
        evidence = row["codec_translation"]
        self.assertEqual(evidence["opaque_events"], ["sample::events::data", "sample::events::topics"])
        self.assertIn(scan.EVENT_ASSUMPTION, evidence["assumptions"])
        self.assertEqual(row["status"], "adapter_required")

    def test_diagnostic_gating(self):
        path = self.folder / "aeneas.log"
        stage = dict(stage="aeneas", status="failed", log=str(path))
        attempt = dict(stages=[stage])
        self.assertFalse(scan._codec_failure(attempt))
        path.write_text("Error: Unimplemented")
        self.assertFalse(scan._codec_failure(attempt))
        path.write_text("Compiler source: interp/InterpStatements.ml, line 616\n")
        self.assertTrue(scan._codec_failure(attempt))
        stage["stage"] = "charon"
        self.assertFalse(scan._codec_failure(attempt))

    def test_charon_artifact_retained_even_if_aeneas_fails(self):
        def stage(name, argv, cwd, out, timeout):
            if name == "charon":
                (out / "contract.llbc").write_text("exact LLBC")
                return dict(stage=name, status="passed")
            return dict(stage=name, status="failed")
        folder = self.folder / "scoped"
        with patch.object(scan, "scan_stage", side_effect=stage):
            attempt, funcs = scan.scan_extract("native", self.folder, folder, 10, start_from="sample::read")
        self.assertEqual((attempt["status"], funcs), ("failed", []))
        self.assertEqual(attempt["artifacts"], {"contract.llbc": digest(folder / "contract.llbc")})
