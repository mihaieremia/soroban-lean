"""Local panel integrity checks without dependency downloads."""
import contextlib
from hashlib import sha256
import io
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from benchmarks.registry import replay


class PanelTests(unittest.TestCase):
    def test_locked_recipes(self):
        cases = json.loads(replay.LOCK.read_text())["cases"]
        self.assertEqual(tuple(c["id"] for c in cases), replay.IDS)
        for case in cases:
            self.assertEqual(case["commands"], replay.commands(case))
            self.assertEqual(case["required"], ["extracted_source", "wasm_test"])
            self.assertIn(case["package"].replace("-", "_") + ".wasm", case["wasm_sha256"])

    def test_changed_inputs_and_archive_keep_denominator(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            source = root / "upstream"
            source.mkdir()

            def git(*args):
                return subprocess.check_output(["git", "-C", source, *args])

            git("init", "-q")
            for file in ("LICENSE", "Cargo.toml", "Cargo.lock", "rust-toolchain.toml", "lib.rs"):
                (source / file).write_text(file)
            git("add", ".")
            git("-c", "user.name=Panel", "-c", "user.email=panel@example.invalid", "commit", "-qm", "test")
            rev = git("rev-parse", "HEAD").decode().strip()
            case = dict(revision=rev, workspace=".", path=".", source="lib.rs", goal_sources=[],
                        archive_sha256=sha256(git("archive", rev)).hexdigest())
            case["inputs"] = replay.inputs(source, case)
            cases = [dict(case, id=name) for name in replay.IDS]
            for name in replay.IDS:
                (root / f"{name}.git").symlink_to(source / ".git")
            cases[0]["archive_sha256"] = "0" * 64
            cases[1]["inputs"] = {**case["inputs"], "Cargo.lock": "1" * 64}
            lock = root / "lock.json"
            lock.write_text(json.dumps({"format": "srbl-property-panel-v1", "cases": cases}))
            out = root / "out"
            args = ["replay.py", "--out", str(out), "--cache", str(root)]
            with patch.object(replay, "LOCK", lock), patch.object(sys, "argv", args), contextlib.redirect_stdout(io.StringIO()):
                self.assertEqual(replay.main(), 1)
            rows = json.loads((out / "summary.json").read_text())["cases"]
            self.assertEqual([row["status"] for row in rows], ["blocked", "blocked", "inputs_matched"])
            self.assertEqual(git("status", "--porcelain"), b"")


if __name__ == "__main__":
    unittest.main()
