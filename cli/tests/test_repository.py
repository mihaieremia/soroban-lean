"""One-command checks use a synthetic workspace and no providers."""
from argparse import ArgumentParser, Namespace
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from srbl_core import hybrid, hybrid_session, repository, workflow
from srbl_core.execution import CheckError, write_json


class Repository(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.workspace = self.root / "contract"
        self.workspace.mkdir()
        (self.workspace / "Cargo.toml").write_text("")
        (self.workspace / "Cargo.lock").write_text("")
        (self.workspace / "lib.rs").write_text(
            "pub fn badge(env: Env, owner: Address) { owner.require_auth(); }")
        abi = dict(name="badge", inputs=[dict(name="owner", type="Address")], outputs=[])
        self.scan = dict(status="completed", workspace=str(self.workspace), packages={"p": dict(
            status="discovered", endpoints=[dict(name="badge", abi=abi)], project=dict(source="lib.rs"))})
        self.out = self.root / "run"

    def options(self, *extra):
        parser = ArgumentParser()
        workflow.configure("repo", parser)
        return parser.parse_args(["--workspace", str(self.root), "--out", str(self.out), *extra],
                                 namespace=Namespace(command="repo"))

    def test_discovery(self):
        for path in ("target/other", ".srbl/draft", "contract/member"):
            (self.root / path).mkdir(parents=True)
            (self.root / path / "Cargo.toml").touch()
        self.assertEqual(repository.discover(self.root), self.workspace)
        (self.workspace / "Cargo.lock").unlink()
        with self.assertRaisesRegex(CheckError, "Cargo.lock"):
            repository.discover(self.root)
        (self.root / "also").mkdir()
        (self.root / "also/Cargo.toml").touch()
        with self.assertRaisesRegex(CheckError, "multiple Cargo roots"):
            repository.discover(self.root)

    def test_provider_opt_in_and_review(self):
        with patch.object(hybrid, "start", side_effect=lambda a: a):
            args = workflow.execute(self.options("--mode", "hybrid", "--provider", "recorded",
                                                 "--spec", "one", "--design", "two", "--knowledge", "index"))
            self.assertTrue(args.repository and args.auto_repair and args.independent_judge and args.require_coverage)
            self.assertEqual((args.spec, args.design, args.knowledge), (Path("one"), Path("two"), Path("index")))

    def test_replay_preserves_open_inference(self):
        self._replay_preserves_open_inference()

    def test_selected_package_scope_and_replay(self):
        self.scan["members"] = {"p": {"status": "selected"}, "mocks": {"status": "excluded"}}
        self._replay_preserves_open_inference("--package", "p")

    def _replay_preserves_open_inference(self, *options):
        def source(args, **kw):
            args.out.mkdir()
            result = dict(exit_code=3, packages={}, coverage={}, assumptions=[], diagnostics=[], sources={},
                          tools={}, lock_sha256="b"*64, dependencies_sha256="a"*64)
            write_json(args.out / "source.json", result)
            return result
        with patch.object(hybrid, "_inputs", return_value={"spec": None}), \
                patch.object(hybrid, "_scan", return_value=self.scan), \
                patch("srbl_core.translation_recovery.recover_scan", return_value=self.scan), \
                patch.object(hybrid.automatic, "automatic", side_effect=source), \
                patch("srbl_core.routing._claude", side_effect=AssertionError):
            report = workflow.execute(self.options(*options))
            if options:
                self.assertEqual(report["repository"]["packages"], ["p"])
                self.assertEqual(report["repository"]["excluded_packages"], ["mocks"])
                self.assertEqual(hybrid_session.load(self.out)["config"]["repo_packages"], ["p"])
                self.assertIn("Excluded contract packages — mocks", (self.out / "repository.md").read_text())
            self.assertTrue(hybrid_session.load(self.out)["config"]["repository"])
            self.assertEqual((report["mode"], report["provider"]["requests"], report["exit_code"]),
                             ("offline", 0, 3))
            self.assertEqual(report["repository"]["inventory"], ["p::badge"])
            row, = report["repository"]["inferences"]
            self.assertEqual((row["kind"], row["intent"], row["status"]), ("authorization", "inferred", "open"))
            args = self.options()
            args.evidence, args.out = self.out, self.root / "repeat"
            result = hybrid.replay(args)
            self.assertEqual((result["status"], result["exit_code"]), ("matched", 3))
            (self.out / "repository.md").write_text("changed")
            with self.assertRaisesRegex(CheckError, "changed evidence"):
                hybrid._receipt(self.out)

    def test_no_scope_extension(self):
        self.assertEqual(repository.collect(self.scan, dict(selected=[]), [], self.root, self.out)["inferences"], [])

    def test_inferred_evidence_does_not_claim_user_intent(self):
        slots = Path(__file__).resolve().parents[2] / "tests/workflow/slots.rs"
        (self.workspace / "lib.rs").write_text(slots.read_text())
        methods = {"__constructor": [], "decrease": [dict(name="amount", type="u32")],
                   "increase": [dict(name="amount", type="u64")]}
        endpoints = [dict(name=k, abi=dict(name=k, inputs=v, outputs=[])) for k, v in methods.items()]
        self.scan["packages"]["p"].update(endpoints=endpoints, wasm=dict(sha256="b"*64))
        self.scan["lockfile"] = dict(after_sha256="a"*64)
        plan = dict(selected=["p::" + name for name in methods])
        result = dict(exit_code=0, status="checked_under_model", sha256="d"*64, replay="passed",
                      theorem_types={"preserved": "e"*64}, bindings=dict.fromkeys(methods), assumptions=["ABI"])
        with patch("srbl_core.storage_workflow.verify", return_value=result) as verify:
            data = repository.collect(self.scan, plan, [], self.root, self.out)
            verify.assert_called_once()
        row, = data["inferences"]
        self.assertIn("ABI", row["assumptions"])
        self.assertEqual(row["proof"], "checked_under_model")
        self.assertEqual(row["checks"][0]["intent"], "inferred")
        self.assertFalse(row["locked"])
        self.assertTrue((self.out / row["model_report"]).is_file())
