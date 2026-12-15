"""Portable controls for the offline setup command."""
import json
import os
from pathlib import Path
import shlex
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import setup_source as source
from srbl_core.execution import CheckError


class SetupTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name).resolve()
        self.member = self.root / "my contract"
        self.member.mkdir()
        self.library = self.root / "soroban lean"
        self.out = self.root / "verification work"
        self.lock = self.root / "Cargo.lock"
        self.lock.write_text("unchanged")
        target = self.root / "rust"
        target.mkdir()
        (target / "libcore-123.rlib").touch()
        self.enter_patch(patch.dict(os.environ))
        self.meta = self.enter_patch(patch.object(source, "cargo_metadata", return_value={
            "workspace_root": str(self.root), "workspace_members": ["b", "c", "a"],
            "packages": [dict(id=name, name=name, targets=[dict(crate_types=[kind])])
                         for name, kind in [("b", "cdylib"), ("c", "lib"),
                                            ("a", "cdylib"), ("other", "cdylib")]]
        }))
        self.doctor = self.enter_patch(patch.object(source, "doctor", return_value={"lake": {"ok": True}}))
        self.enter_patch(patch.object(source, "bridge_paths"))
        self.cache = self.enter_patch(patch.object(source, "prepare"))
        self.rustc = self.enter_patch(patch.object(source, "run", return_value=str(target) + "\n"))
        self.deps = self.enter_patch(patch.object(source, "resolve_project"))

    def enter_patch(self, context):
        self.addCleanup(context.stop)
        return context.start()

    def setup_source(self):
        return source.setup(self.member, self.library, self.out)

    def test_selects_workspace_contracts_and_preserves_inputs(self):
        report = self.setup_source()
        self.assertEqual(report["exit_code"], 0)
        self.assertEqual(report["status"], "ready")
        self.assertEqual(json.loads((self.out / "setup.json").read_text()), report)
        self.assertEqual(json.loads(Path(report["spec"]).read_text()), {
            "format": "srbl-spec-v1", "entrypoints": ["a::*", "b::*"], "infer": True, "properties": []
        })
        command = shlex.split(report["next_command"])
        self.assertEqual(command[command.index("--spec") + 1], report["spec"])
        self.assertEqual(command[command.index("--workspace") + 1], str(self.root))
        self.assertEqual([c.args[1] for c in self.deps.call_args_list], ["a", "b"])
        self.assertEqual(os.environ["CARGO_NET_OFFLINE"], "true")
        self.assertEqual(self.lock.read_text(), "unchanged")
        self.assertEqual(list(self.member.iterdir()), [])

    def test_partial_readiness_keeps_editable_draft(self):
        self.lock.unlink()
        self.cache.side_effect = CheckError("missing Lean dependencies")
        self.rustc.side_effect = FileNotFoundError("missing rustc")
        self.doctor.return_value = {"charon": {"ok": False}}
        report = self.setup_source()
        self.assertEqual(report["exit_code"], 3)
        self.assertEqual(report["status"], "incomplete")
        for text in ("charon", "missing Lean dependencies", "wasm32v1-none", "Cargo.lock"):
            self.assertIn(text, " ".join(report["diagnostics"]))
        self.assertTrue(Path(report["spec"]).is_file())
        self.assertFalse(self.lock.exists())
        self.deps.assert_not_called()

    def test_dependency_failure_is_scoped(self):
        self.deps.side_effect = [None, CheckError("uncached crate")]
        report = self.setup_source()
        self.assertEqual(report["exit_code"], 3)
        self.assertIn("for b", report["diagnostics"][0])
        self.assertIn("uncached crate", report["diagnostics"][0])

    def test_existing_setup_prevents_partial_rewrite(self):
        self.out.mkdir()
        existing = self.out / "setup.json"
        existing.write_text("preserve")
        report = self.setup_source()
        self.assertEqual(report["exit_code"], 2)
        self.assertEqual(existing.read_text(), "preserve")
        self.assertFalse((self.out / "spec.json").exists())

    def test_dangling_spec_link_refused(self):
        self.out.mkdir()
        target = self.root / "untouched"
        (self.out / "spec.json").symlink_to(target)
        self.assertEqual(self.setup_source()["exit_code"], 2)
        self.assertFalse(target.exists())
        self.assertFalse((self.out / "setup.json").exists())

    def test_no_contract_no_output(self):
        self.meta.return_value["workspace_members"] = ["c"]
        self.assertEqual(self.setup_source()["exit_code"], 2)
        self.assertFalse(self.out.exists())
        self.deps.assert_not_called()
