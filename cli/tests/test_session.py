"""Offline session controls with synthetic workspace and verifier results."""
from argparse import Namespace
import json
from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import session
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError, write_json
from srbl_core.goals import STATUS


class SessionTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.source = self.root / "src/lib.rs"
        self.source.parent.mkdir()
        self.source.write_text("pub fn sum(a: u32, b: u32) -> u32 { a + b }")
        (self.root / "Cargo.toml").write_text(
            '[package]\nname="sample"\nversion="0.1.0"\n[lib]\ncrate-type=["cdylib"]\n')
        (self.root / "SorobanLean").mkdir()
        (self.root / "SorobanLean/ProofAudit.lean").touch()
        self.base = self.root / "session"
        self.args = Namespace(workspace=self.root, out=self.base, storage_manifest=[], expect=None,
                              jobs=1, soroban_lean=self.root, stop_after="infer")
        self.calls = []
        self.code = 0
        self.verified_jobs = []

    def fake_workers(self):
        metadata = dict(workspace_root=str(self.root), workspace_members=["id"], packages=[
            dict(id="id", name="sample", manifest_path=str(self.root / "Cargo.toml"),
                 targets=[dict(src_path=str(self.source), crate_types=["cdylib"])])])

        def scan(args):
            args.out.mkdir()
            path = args.out / "report.json"
            doc = dict(status="completed", counts={}, workspace=str(self.root), packages={}, report=str(path))
            write_json(path, doc)
            return doc

        def verify(args):
            self.verified_jobs.append(args.jobs)
            args.out.mkdir()
            doc = dict(format="srbl-source-v1", diagnostics=[])
            if not self.code:
                doc["sha256"] = fingerprint(doc)
            doc.update(status=STATUS[self.code], exit_code=self.code)
            write_json(args.out / "source.json", doc)
            write_json(args.out / "report.json", doc)
            return doc

        def execute(argv, cwd, stream, seconds):
            name = argv[-2]
            self.calls.append(name)
            try:
                session._worker(cwd, name, Path(argv[-1]))
            except CheckError as error:
                stream.write(str(error).encode())
                stream.flush()
                return 2
            return 0

        for target, func in [
                ("srbl_core.session.offline", lambda: None),
                ("srbl_core.session.doctor", lambda cwd: {"cargo": {"ok": True}}),
                ("srbl_core.session.cargo_metadata", lambda *a: metadata),
                ("srbl_core.automatic.cargo_metadata", lambda *a: metadata),
                ("srbl_core.session.scan_workspace", scan),
                ("srbl_core.automatic.automatic", verify),
                ("srbl_core.stages._execute", execute)]:
            obj = patch(target, func)
            obj.start()
            self.addCleanup(obj.stop)

    @unittest.skipUnless(shutil.which("cargo"), "Cargo metadata unavailable")
    def test_isolated_worker(self):
        state = session.start(self.args)
        self.assertEqual(state["status"], "paused", state)
        self.assertEqual(state["completed"][0]["stage"], "infer")
        self.assertIn("sum", session._checkpoint(state, "infer")["candidates"]["sample"])
        with self.assertRaises(FileExistsError):
            session.start(self.args)

    def test_pause_resume_reset_and_preserve_verdict(self):
        self.fake_workers()
        first = session.start(self.args)
        self.assertIsNone(first["source"])
        self.assertEqual(first, session.status(self.base))
        second = session.resume(self.base, stop_after="formalize", jobs=2)
        self.assertEqual(second["jobs"], 2)
        self.assertIsNone(second["source"])
        self.code = 3
        last = session.resume(self.base, jobs=3)
        self.assertEqual(self.verified_jobs, [3])
        self.assertEqual((last["status"], last["exit_code"]), ("incomplete", 3))
        self.assertEqual(self.calls, list(session.STAGES))
        source = Path(last["source"])
        with self.assertRaisesRegex(CheckError, "finished"):
            session.resume(self.base)
        reset = session.reset(self.base, "prove")
        self.assertIsNone(reset["source"])
        self.assertEqual(reset["history"][0]["source"], str(source))
        self.code = 0
        fresh = session.resume(self.base)
        self.assertEqual(self.calls, [*session.STAGES, "prove"])
        self.assertEqual(json.loads(source.read_text())["status"], "incomplete")
        self.assertNotEqual(fresh["source"], str(source))
        self.assertEqual(fresh["status"], "satisfied")
        Path(fresh["source"]).write_text("{}")
        with self.assertRaisesRegex(CheckError, "reset prove"):
            session.status(self.base)

    def test_receipt_must_match_expected_even_on_zero_exit(self):
        self.fake_workers()
        self.args.expect = "0" * 64
        self.args.stop_after = None
        state = session.start(self.args)
        self.assertEqual(state["exit_code"], 2)
        self.assertIn("invalid verifier receipt", state["pending"]["diagnostics"])
        self.assertIsNone(state["source"])
        self.assertEqual(len(state["completed"]), 4)

    def test_inputs_and_budgets(self):
        self.fake_workers()
        session.start(self.args)
        original = self.source.read_text()
        self.source.write_text("")
        bad = session.resume(self.base)
        self.assertEqual(bad["exit_code"], 2)
        self.assertIn("reset infer", bad["pending"]["diagnostics"][0])
        self.source.write_text(original)
        self.assertEqual(session.resume(self.base)["exit_code"], 2)
        self.assertEqual(self.calls, ["infer", "pre-translate"])
        recovered = session.resume(self.base, attempts=2, stop_after="pre-translate")
        self.assertEqual(recovered["status"], "paused")
        self.assertEqual(len(recovered["completed"][1]["attempts"]), 2)
        self.assertEqual(recovered["completed"][1]["attempts"][0], bad["pending"]["attempts"][0])

    def test_checkpoint_and_artifact_drift(self):
        self.fake_workers()
        self.args.stop_after = "translate"
        initial = session.start(self.args)
        Path(session._checkpoint(initial, "translate")["report"]).write_text("{}")
        with self.assertRaisesRegex(CheckError, "reset translate"):
            session.resume(self.base)
        state = session.reset(self.base, "translate")
        Path(state["completed"][0]["checkpoint"]).write_text("{}")
        with self.assertRaisesRegex(CheckError, "reset infer"):
            session.resume(self.base)
        self.assertEqual(len(session.reset(self.base, "infer")["history"]), 2)
        self.assertEqual(session.resume(self.base)["status"], "satisfied")

    def test_unreachable_and_concurrent_operations(self):
        self.fake_workers()
        session.start(self.args)
        with self.assertRaisesRegex(CheckError, "not reached"):
            session.reset(self.base, "prove")
        with self.assertRaisesRegex(CheckError, "already completed"):
            session.resume(self.base, stop_after="infer")
        with session._lock(self.base), self.assertRaisesRegex(CheckError, "another process"):
            session.resume(self.base)


if __name__ == "__main__":
    unittest.main()
