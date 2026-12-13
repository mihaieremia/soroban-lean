"""Portable controls for stage retries, diagnostics and resource limits."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.execution import CheckError
from srbl_core.stages import run_stage


def python(source):
    return [sys.executable, "-I", "-c", source]


class StageTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.cwd = Path(tmp.name).resolve()
        self.out = self.cwd / "runs"

    def stage(self, command, **kwargs):
        return run_stage("prove", command, self.cwd, self.out, **kwargs)

    def test_feedback_and_immutable_checkpoints(self):
        checkpoints = []

        def command(number, diagnostics):
            if number == 1:
                self.assertEqual(diagnostics, [])
                return python(r'print("\033[31mgoal missing\033[0m"); raise SystemExit(2)')
            self.assertEqual(number, 2)
            self.assertEqual(diagnostics, ["goal missing"])
            diagnostics.clear()
            return python("print('checked')")

        result = self.stage(command, checkpoint=checkpoints.append)
        self.assertEqual((result["status"], result["exit_code"]), ("passed", 0))
        self.assertEqual([len(s["attempts"]) for s in checkpoints], [1, 2])
        self.assertEqual(result["attempts"][0]["diagnostics"], ["goal missing"])
        self.assertEqual(Path(result["attempts"][1]["log"]).read_text(), "checked\n")
        self.assertEqual(result["elapsed"], sum(r["elapsed"] for r in result["attempts"]))

    def test_validation_failure_cannot_pass(self):
        def check(log):
            self.assertEqual(log.read_text(), "candidate\n")
            raise CheckError("unknown theorem")

        result = self.stage(python("print('candidate')"), attempts=1, check=check)
        self.assertEqual(result["status"], "exhausted")
        self.assertEqual(result["attempts"][0]["returncode"], 0)
        self.assertEqual(result["diagnostics"], ["unknown theorem"])
        self.assertNotEqual(result["exit_code"], 0)

    def test_terminal_disposition_no_retry(self):
        result = self.stage(python("raise SystemExit(3)"), terminal_codes=(1, 3, 4))
        self.assertEqual((result["status"], result["exit_code"]), ("failed", 3))
        self.assertEqual(len(result["attempts"]), 1)

    def test_resume_debits_time_and_attempts(self):
        first = self.stage(python("print('more'); raise SystemExit(1)"), attempts=1)
        history = first["attempts"]
        for opts in (dict(attempts=1), dict(budget=first["elapsed"])):
            result = self.stage(lambda *_: self.fail("spent budget"), previous=history, **opts)
            self.assertEqual(result["status"], "exhausted")
        second = self.stage(python("pass"), previous=history)
        self.assertEqual([r["number"] for r in second["attempts"]], [1, 2])
        self.assertEqual(second["status"], "passed")
        self.assertEqual(len(history), 1)
        with self.assertRaises(CheckError):
            self.stage(python("pass"), previous=second["attempts"])

    def test_timeout_and_resume(self):
        result = self.stage(python("import time; time.sleep(20)"), budget=0.1)
        self.assertEqual(result["status"], "exhausted")
        self.assertEqual(len(result["attempts"]), 1)
        self.assertEqual(result["attempts"][0]["status"], "timeout")
        self.assertEqual(self.stage(python("pass"), previous=result["attempts"])["status"], "passed")

    def test_interrupt_records_failed_attempt(self):
        checkpoints = []
        with patch("srbl_core.stages._execute", side_effect=KeyboardInterrupt), self.assertRaises(KeyboardInterrupt):
            self.stage(python("pass"), checkpoint=checkpoints.append)
        self.assertEqual(checkpoints[0]["attempts"][0]["status"], "interrupted")
        self.assertEqual(self.stage(python("pass"), previous=checkpoints[0]["attempts"])["exit_code"], 0)

    def test_diagnostics_bounded_and_file_exclusive(self):
        result = self.stage(python("print('x'*50000); raise SystemExit(9)"), attempts=1)
        self.assertLessEqual(len(result["diagnostics"][0]), 1024)
        with self.assertRaises(FileExistsError):
            self.stage(python("pass"))
        self.assertGreater((self.out / "attempt-1.log").stat().st_size, 50000)

    def test_invalid_budget_or_command(self):
        for opts in (dict(budget=0), dict(budget=True), dict(timeout=float("nan")),
                     dict(attempts=1.5), dict(timeout=float("inf")), dict(previous=[{}])):
            with self.subTest(opts=opts), self.assertRaises(CheckError):
                self.stage(python("pass"), **opts)
        with self.assertRaises(CheckError):
            self.stage("echo unexpected shell command")
