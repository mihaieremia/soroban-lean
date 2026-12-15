"""Portable controls for the native workspace driver."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import automatic as auto
from srbl_core import native_extract
from srbl_core.execution import CheckError


class SourceDriver(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.out = Path(work.name)

    def rules(self, entry):
        path = self.out / "rules.json"
        path.write_text(json.dumps(dict(format="srbl-source-rules-v1", packages={"p": {"cap": entry}})))
        return auto.rules_from(path)

    def test_strict_rules(self):
        valid = dict(operation="min", source="policy")
        self.assertEqual(self.rules(valid), {("p", "cap"): [valid]})
        for entry in [[], {}, [valid, None], dict(valid, ignored=True), dict(valid, source=" "),
                      dict(source="policy", proposition="True"), dict(valid, operation="expr"),
                      dict(valid, operation="fee-floor", denominator=True)]:
            with self.subTest(entry=entry), self.assertRaises(CheckError):
                self.rules(entry)

    def test_override(self):
        supplied = dict(source="policy", operation="max")
        abi = dict(name="cap", inputs=[dict(type="u32")] * 2, outputs=["u32"])
        src = "pub fn cap(env: Env, x: u32, y: u32) -> u32 { if x > y { y } else { x } }"
        args = (src, abi, "p.Policy.cap")
        self.assertEqual(auto.propose(*args, None)[0]["id"], "u32-min")
        self.assertEqual(auto.propose(*args, supplied)[0]["id"], "u32-max")
        abi["outputs"] = ["i32"]
        with self.assertRaises(CheckError):
            auto.propose(*args, supplied)

    def test_no_credit_for_opaque_or_ambiguous_origins(self):
        root = dict(mode="native", origin="crate", lean=["p.Policy.cap"], dispatchers=["d"],
                    rust="p::cap", file="src/lib.rs", span={"beg": {}, "end": {}})
        entry = dict(name="cap", evidence=[root])
        fn = dict(id=1, name="cap", local=True, public=True, path=root["rust"], file=root["file"],
                  span=root["span"], lean_candidates=root["lean"], body_available=True, calls=[2],
                  unresolved_calls=0)
        with patch.object(native_extract, "scan_extract", return_value=({"status": "generated"}, [])), \
             patch.object(native_extract, "link_sources", return_value=[fn]):
            with self.assertRaisesRegex(CheckError, "unresolved"):
                auto.isolate(self.out, "p", entry, self.out)
            entry["evidence"].append(root)
            with self.assertRaisesRegex(CheckError, "dispatcher"):
                auto.isolate(self.out, "p", entry, self.out)

    def summary(self, statuses, code=0, expected=None):
        rows = [dict(status=status, origin="supplied") for status in statuses]
        project = dict(inventory="discovered", endpoints={"cap": dict(properties=rows)})
        report = dict(packages={"p": project}, diagnostics=[])
        return auto.summarize(self.out, report, {code}, expected)

    def test_every_rule_counts(self):
        success = "proved_under_assumptions"
        for state, code in [("open", 3), ("translation_blocked", 3), ("no_rule", 3),
                            ("specification_blocked", 3), ("refuted", 1)]:
            result = self.summary([success, state], 1 if code == 1 else 0)
            self.assertEqual(result["coverage"]["verdicts"], {state: 1})
            self.assertEqual(result["exit_code"], code)
            self.assertNotIn("sha256", result)
        pin = self.summary([success])["sha256"]
        self.assertEqual(self.summary([success], expected=pin)["exit_code"], 0)
        self.assertEqual(self.summary([success, success], expected=pin)["exit_code"], 4)

    def test_adapter_credit_cannot_be_promoted(self):
        report = self.summary(["checked_under_adapter", "proved_under_assumptions"])
        self.assertEqual(report["coverage"]["verdicts"], {"checked_under_adapter": 1})
        self.assertEqual(report["coverage"]["source_attempts"],
                         {"checked_under_adapter": 1, "proved_under_assumptions": 1})
        self.assertEqual(report["exit_code"], 0)

    def test_unknown_inventory(self):
        report = dict(packages={"p": dict(inventory="build_failed", endpoints={})}, diagnostics=[])
        result = auto.summarize(self.out, report, {0}, None)
        self.assertEqual(result["coverage"]["unknown_packages"], 1)
        self.assertEqual(result["exit_code"], 3)
        self.assertNotIn("sha256", result)
