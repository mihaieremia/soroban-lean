"""Run directly from a checkout with the pinned Lean toolchain."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


class Register(unittest.TestCase):
    def check_case(self, update, rule, code, status, *options):
        with tempfile.TemporaryDirectory() as work:
            out = Path(work) / "case"
            proc = subprocess.run([sys.executable, Path(__file__).with_name("stateful.py"),
                                   "--update", update, "--rule", rule, "--out", out, *options],
                                  text=True, capture_output=True, timeout=75)
            self.assertEqual(proc.returncode, code, proc.stderr)
            report = json.loads((out / "report.json").read_text())
            self.assertEqual(report, json.loads(proc.stdout))
            self.assertEqual((report["scope"], report["status"]), ("model", status))
            lean = (out / "Register.lean").read_text()
            self.assertEqual("theorem verdict" in lean, code != 3)
            self.assertEqual("¬ Satisfies" in lean, code == 1)
            return report["observed"], report["expected"]

    def test_matched(self):
        self.check_case("replace", "latest", 0, "proved", "--initial", "5", "--calls")
        self.check_case("accumulate", "total", 0, "proved")

    def test_incompatible(self):
        self.assertEqual(self.check_case("replace", "total", 1, "refuted"), (3, 7))
        self.assertEqual(self.check_case("accumulate", "latest", 1, "refuted"), (7, 3))

    def test_single_sample(self):
        self.assertEqual(self.check_case("replace", "total", 3, "inconclusive", "--calls", "7"), (7, 7))


if __name__ == "__main__":
    unittest.main()
