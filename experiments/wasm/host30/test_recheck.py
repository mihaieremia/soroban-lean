"""Offline negative controls for the host replay. The full replay also checks a changed XDR in Lean."""
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("host30_recheck", HERE / "recheck.py")
replay = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(replay)


class Controls(unittest.TestCase):
    def test_artifact_changed(self):
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            artifact = root / "changed.wasm"
            raw = bytearray.fromhex((HERE.parent / "fee.wasm.hex").read_text())
            raw[-1] ^= 1
            artifact.write_bytes(raw)
            out = root / "out"
            result = subprocess.run([sys.executable, HERE / "recheck.py", artifact, "--out", out],
                                    capture_output=True, text=True)
            self.assertEqual(result.returncode, 3)
            self.assertEqual(json.loads((out / "report.json").read_text()),
                             {"status": "incomplete", "error": "artifact changed"})
            self.assertFalse((out / "cargo.log").exists())

    def test_host_bindings(self):
        artifact = json.loads((HERE.parent / "certificate.json").read_bytes())["artifact"]
        observed = "00000010000000010000000200000003000000110000000300000003"
        frame = ["30.0.1", "30", artifact, "20", "3", observed, "1", "1"]
        self.assertEqual(replay.parse(" ".join(frame), (20, 3), artifact),
                         dict(amount=20, requested=3, xdr=observed, cpu=1, memory=1))
        for index, value in [(0, "30.0.0"), (1, "29"), (2, "f" * 64), (3, "21"), (4, "4"), (5, "ff")]:
            altered = frame.copy()
            altered[index] = value
            with self.subTest(index=index), self.assertRaises(ValueError):
                replay.parse(" ".join(altered), (20, 3), artifact)
        for byte in range(28):
            changed = bytearray.fromhex(observed)
            changed[byte] ^= 1
            frame[5] = changed.hex()
            with self.subTest(byte=byte), self.assertRaisesRegex(ValueError, "unexpected fee vector XDR"):
                replay.parse(" ".join(frame), (20, 3), artifact)

    def test_missing_case(self):
        with self.assertRaisesRegex(ValueError, "missing or reordered"):
            replay.statements([])


if __name__ == "__main__":
    unittest.main()
