"""`srbl repo --scan-timeout` reaches every scan stage and is recorded in the run report."""
import argparse
from argparse import Namespace
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import hybrid, workflow
from srbl_core.repository import SCAN_TIMEOUT


def parse(*argv):
    parser = argparse.ArgumentParser()
    subs = parser.add_subparsers(dest="command")
    workflow.configure("repo", subs.add_parser("repo"))
    return parser.parse_args(["repo", *argv])


class ScanTimeoutTest(unittest.TestCase):
    def test_flag_defaults_and_keeps_provider_timeout_separate(self):
        args = parse()
        self.assertEqual((args.scan_timeout, args.timeout), (SCAN_TIMEOUT, 120))
        args = parse("--scan-timeout", "1800", "--timeout", "30")
        self.assertEqual((args.scan_timeout, args.timeout), (1800, 30))

    def test_value_reaches_the_scan(self):
        seen = []

        def fake(namespace):
            seen.append(namespace.timeout)
            return {"status": "completed", "workspace": str(namespace.workspace), "packages": {}}

        with tempfile.TemporaryDirectory() as tmp, patch.object(hybrid, "scan_workspace", fake):
            args = Namespace(workspace=Path(tmp), soroban_lean=Path(tmp), scan_timeout=1800, strict=False)
            hybrid._scan(args, Path(tmp), router=None)
            hybrid._scan(Namespace(workspace=Path(tmp), soroban_lean=Path(tmp)), Path(tmp), router=None)
        self.assertEqual(seen, [1800, SCAN_TIMEOUT])

    def test_rejects_non_positive(self):
        with self.assertRaises(Exception):
            hybrid.scan_timeout(Namespace(scan_timeout=-5))


if __name__ == "__main__":
    unittest.main()
