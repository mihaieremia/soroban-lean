import json
import os
from types import SimpleNamespace
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.demo import demo, new_run, prepare
from srbl_core.execution import CheckError


class DemoTests(unittest.TestCase):
    def test_existing_directory_unchanged(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work) / "previous run"
            self.assertEqual(new_run(folder), folder.resolve())
            with self.assertRaises(FileExistsError):
                new_run(folder)

    @patch.dict(os.environ, {"PATH": ""})
    def test_missing_tool(self):
        with tempfile.TemporaryDirectory() as d:
            with self.assertRaisesRegex(CheckError, "rustup toolchain install"):
                prepare("fee", Path(__file__).resolve().parents[2], Path(d))

    def test_counter_assumptions_come_from_full_report(self):
        with tempfile.TemporaryDirectory() as work, patch.dict(os.environ):
            root = Path(work)
            args = SimpleNamespace(name="counters", out=root / "demo", soroban_lean=root)
            report = args.out / "verification/report.json"

            def suite(manifest, project, folder):
                folder.mkdir()
                report.write_text(json.dumps(dict(status="checks_passed", assumptions=["model"])))
                return dict(status="checks_passed", report=str(report))

            with patch("srbl_core.demo.prepare", return_value=(root, root)), patch("srbl_core.demo.run_suite", suite):
                result, code = demo(args)
            self.assertEqual(code, 0)
            self.assertEqual(result["assumptions"], ["model"])
