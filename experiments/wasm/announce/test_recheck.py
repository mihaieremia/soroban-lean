"""Small input controls plus a supplied-module regression run by replay.sh."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

from experiments.wasm.announce.recheck import HERE, ROOT, check_inputs, digest, statements


class AnnouncementTests(unittest.TestCase):
    def setUp(self):
        self.pins = json.loads((HERE / "certificate.json").read_bytes())

    def test_locked_sources(self):
        for name, expected in self.pins["sources"].items():
            self.assertEqual(digest(ROOT / name), expected, name)

    def test_missing_binding_or_capacity(self):
        check_inputs(self.pins)
        for key in ("host", "resources"):
            for name in self.pins[key]:
                changed = dict(self.pins[key])
                del changed[name]
                with self.assertRaises(ValueError):
                    check_inputs({**self.pins, key: changed})

    def test_weaker_statements(self):
        rows = ["SRBL_THEOREM_TYPE " + json.dumps(dict(name=name, type="True"))
                for name in self.pins["statements"]]
        with self.assertRaisesRegex(ValueError, "statement set changed"):
            statements("\n".join(rows), self.pins)

    @unittest.skipUnless(os.getenv("SRBL_ANNOUNCE_WASM"), "supply the checked module with replay.sh")
    def test_valid_but_changed_wasm(self):
        artifact = Path(os.environ["SRBL_ANNOUNCE_WASM"])
        self.assertEqual(digest(artifact), self.pins["artifact"])
        with tempfile.TemporaryDirectory() as work:
            for offset, old, new in ((0x2d, 48, 49), (0x101, 0x83, 0x85)):
                # Change the require_auth import, then change reachable i64.and to i64.xor.
                buf = bytearray(artifact.read_bytes())
                self.assertEqual(buf[offset], old)
                buf[offset] = new
                path = Path(work) / f"{offset}.wasm"
                path.write_bytes(buf)
                subprocess.run(["wasm-tools", "validate", path], check=True)
                out = Path(work) / str(offset)
                run = subprocess.run([sys.executable, HERE / "recheck.py", path, "--out", out],
                                     capture_output=True)
                self.assertEqual(run.returncode, 3)
                report = json.loads((out / "report.json").read_bytes())
                self.assertEqual(report["status"], "incomplete")
                self.assertEqual(report["error"], "artifact changed")
                self.assertFalse((out / "lean.log").exists())
