import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.demo import new_run, prepare
from srbl_core.execution import CheckError


class DemoTests(unittest.TestCase):
    def test_existing_directory_unchanged(self):
        with tempfile.TemporaryDirectory() as work:
            folder = Path(work) / "previous run"
            self.assertEqual(new_run(folder), folder)
            with self.assertRaises(FileExistsError):
                new_run(folder)

    @patch.dict(os.environ, {"PATH": ""})
    def test_missing_tool(self):
        with tempfile.TemporaryDirectory() as d:
            with self.assertRaisesRegex(CheckError, "rustup toolchain install"):
                prepare("fee", Path(__file__).resolve().parents[1], Path(d))
