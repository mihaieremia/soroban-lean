"""Primed projects can share Lake path resolution, never Lean process state."""
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import Mock, patch

from srbl_core import lean_env


class LeanEnvironment(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.cwd = Path(work.name)
        (self.cwd / "lakefile.toml").touch()
        self.paths = dict(PATH="/toolchain/bin", LEAN_PATH="/workspace/lib", LEAN_SYSROOT="/toolchain")

    def test_scoped_paths_new_process_per_check(self):
        env = dict(PATH="/bin", GIT_ALLOW_PROTOCOL="file")
        result = subprocess.CompletedProcess([], 0, stdout=json.dumps(self.paths))
        with patch.object(subprocess, "run", return_value=result) as lookup:
            context = lean_env.resolve(self.cwd, env)
            run = Mock()
            for source in ("Signatures.lean", "challenge.lean", "SrblProof.lean"):
                lean_env.check(run, self.cwd, [source], self.cwd / "log", 90, context)
                run.assert_called_with(["lean", source], self.cwd, self.cwd / "log",
                                       timeout=90, env=env | self.paths)
            self.assertEqual(run.call_count, 3)
            lookup.assert_called_once()
            self.assertEqual(lookup.call_args.kwargs["cwd"], self.cwd)
            self.assertEqual(env["PATH"], "/bin")

    def test_unavailable_or_unexpected_output_uses_original_launcher(self):
        env = dict(PATH="/bin")
        for code, data in [(1, self.paths), (0, {}), (0, dict(self.paths, EXTRA="value"))]:
            result = subprocess.CompletedProcess([], code, stdout=json.dumps(data))
            with patch.object(subprocess, "run", return_value=result):
                self.assertEqual(lean_env.resolve(self.cwd, env), (["lake", "env", "lean"], env))

    def test_no_project_does_not_probe(self):
        with patch.object(subprocess, "run") as lookup:
            self.assertEqual(lean_env.resolve(self.cwd / "other"), (["lake", "env", "lean"], None))
            lookup.assert_not_called()
