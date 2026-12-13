"""Portable controls for scoped source matching and native trait extraction."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import native_extract as native
from srbl_core.execution import CheckError


class ScopedExtraction(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.workspace = Path(work.name)
        self.lean = self.workspace / "lean"
        self.root = "p.budget.Quota.Insts.Limit.allowed"
        self.selector = "{impl p::budget::Limit for _}::allowed"
        self.origin = dict(mode="native", origin="crate", lean=[self.root], dispatchers=["d"],
                           file="src/lib.rs", rust="p::budget::allowed", llbc_id=9,
                           span=dict(beg=dict(line=17, col=8), end=dict(line=17, col=74)),
                           artifact=str(self.workspace / "scan/EndpointScan/Funs.lean"))
        self.entry = dict(name="allowed", evidence=[self.origin])
        self.fn = dict(id=9, name="allowed", local=True, public=True, path=self.origin["rust"],
                       file=self.origin["file"], span=self.origin["span"], lean_candidates=[self.root],
                       body_available=True, calls=[], unresolved_calls=0, selector=self.selector)

    def test_same_line_uses_original_columns_and_id(self):
        self.origin["lean"].append("p.budget.Quota.pad")
        with patch.object(native, "link_sources", return_value=[self.fn]) as link:
            root, origin = native.native_origin(self.entry)
            self.assertTrue(link.call_args.kwargs["full_span"])
            self.assertEqual(root, self.root)
            self.assertEqual(origin["lean"], [self.root])
            for change in (dict(id=10), dict(lean_candidates=self.origin["lean"]),
                           dict(span=dict(self.fn["span"], beg=dict(line=17, col=9)))):
                link.return_value = [dict(self.fn, **change)]
                with self.assertRaises(CheckError):
                    native.native_origin(self.entry)

    def extract(self, mode, workspace, lean, timeout, cargo_args, start_from):
        module = lean / "EndpointScan"
        module.mkdir(parents=True)
        if start_from == self.selector:
            return dict(status="generated"), []
        (module / "FunsExternal_Template.lean").touch()
        return dict(status="failed"), []

    def test_trait_retry_uses_clean_output_and_new_scoped_id(self):
        with patch.object(native, "scan_extract", side_effect=self.extract) as scan, \
             patch.object(native, "link_sources", side_effect=[[self.fn], [dict(self.fn, id=1)]]), \
             patch.object(native, "review", return_value={"status": "matched"}) as review:
            root, origin = native.isolate(self.workspace, "p", self.entry, self.lean)
            self.assertEqual(origin["translation_review"], {"status": "matched"})
            self.assertEqual(review.call_args.args[-1], [self.root.replace(".", "::"), self.selector])
            self.assertEqual(root, self.root)
            self.assertEqual([call.kwargs["start_from"] for call in scan.call_args_list],
                             [self.root.replace(".", "::"), self.selector])
            self.assertTrue((self.workspace / "lean-direct/extraction.json").exists())
            self.assertTrue((self.lean / "closure.json").exists())

    def test_trait_retry_rejects_wrong_span(self):
        other = dict(self.fn, span=dict(self.fn["span"], end=dict(line=17, col=75)))
        with patch.object(native, "scan_extract", side_effect=self.extract), \
             patch.object(native, "link_sources", side_effect=[[self.fn], [other]]), \
             self.assertRaisesRegex(CheckError, "source span"):
            native.isolate(self.workspace, "p", self.entry, self.lean)

    def test_ambiguous_scoped_definition_never_gets_credit(self):
        ambiguous = dict(self.fn, lean_candidates=[self.root, "p.other.allowed"])

        def generated(*args, **kwargs):
            self.extract(*args, **kwargs)
            return dict(status="generated"), []

        with patch.object(native, "scan_extract", side_effect=generated) as scan, \
             patch.object(native, "link_sources", side_effect=[[ambiguous], [self.fn], [ambiguous]]), \
             self.assertRaisesRegex(CheckError, "source span"):
            native.isolate(self.workspace, "p", self.entry, self.lean)
        self.assertEqual(scan.call_count, 2)

    def test_scoped_replays_only_the_pinned_ethnum_adjustment(self):
        import json
        crate = self.workspace / "compatibility/ethnum-1.5.2"
        file = crate / "src/error.rs"
        file.parent.mkdir(parents=True)
        file.write_text("model")
        compat = dict(package="ethnum", version="1.5.2", path=str(crate),
                      file="src/error.rs", patched_sha256=native.digest(file))
        self.origin.update(compatibility=compat)
        self.assertEqual(native._cargo_args("p", self.origin),
                         ["--locked", "--package", "p", "--lib", "--config",
                          "paths=" + json.dumps([str(crate)], ensure_ascii=False)])
        file.write_text("changed")
        with self.assertRaisesRegex(CheckError, "changed compatibility"):
            native._cargo_args("p", self.origin)
        compat.update(package="other")
        with self.assertRaisesRegex(CheckError, "unexpected extraction"):
            native._cargo_args("p", self.origin)
