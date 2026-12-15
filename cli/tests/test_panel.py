"""Offline checks for the installed panel and restricted certificate boundary."""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[2]
PANEL = ROOT / "cli/tests/fixtures/panel.lock.json"


@unittest.skipUnless(os.getenv("SRBL_E2E") == "1", "requires installed wheel")
class Panel(unittest.TestCase):
    def test_missing_cache_retains_all_rows(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp) / "attempt"
            cmd = [os.environ["SRBL_BIN"], "bench", "--panel", PANEL, "--offline",
                   "--cache", Path(tmp) / "missing", "--out", out, "--json"]
            process = subprocess.run(cmd, cwd=tmp, capture_output=True, timeout=60)
            self.assertEqual(process.returncode, 2)
            result = json.loads(process.stdout)
            self.assertEqual(result["blocked"], 3)
            self.assertEqual(result["independently_accepted"], 0)
            self.assertEqual([r["id"] for r in result["rows"]],
                             [r["id"] for r in json.loads(PANEL.read_bytes())["cases"]])
            self.assertTrue(all(r["exports"] is None for r in result["rows"]))
            self.assertTrue(all((out / r["log"]).is_file() for r in result["rows"]))
            self.assertIn("0/3", (out / "scorecard.md").read_text())
            self.assertEqual(subprocess.run(cmd, cwd=tmp, capture_output=True).returncode, 2)
            self.assertEqual(json.loads((out / "scorecard.json").read_bytes())["rows"], result["rows"])

    def test_refuse_stronger_goal_and_changed_rechecker(self):
        program = """
import json, sys
from pathlib import Path
from srbl_core.check import recheck_export
from srbl_core.execution import CheckError
root = Path(sys.argv[1])
experiment = root / 'experiments/wasm'
cert = experiment / 'certificate.json'
def goal(key):
    return json.loads((root / ('examples/verification/fee-' + key + '.goals.json')).read_bytes())
def refused(file, spec):
    try:
        recheck_export(file, spec, Path('unused'), Path.cwd())
    except CheckError:
        return
    raise AssertionError('unexpectedly accepted')
refused(cert, goal('export'))
changed = Path('certificate.json')
changed.write_bytes(cert.read_bytes())
Path('recheck.py').write_text('raise RuntimeError()')
refused(changed, goal('restricted'))
if recheck_export(cert, goal('restricted'), changed, Path.cwd()) is not None:
    raise AssertionError('wrong bytes accepted')
"""
        with tempfile.TemporaryDirectory() as tmp:
            subprocess.run([Path(os.environ["SRBL_BIN"]).with_name("python"), "-I", "-c", program, ROOT],
                           cwd=tmp, check=True, timeout=30)


if __name__ == "__main__":
    unittest.main()
