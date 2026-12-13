"""Portable controls for offline source replay. No Lean installation required."""
import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.execution import CheckError, write_json
from srbl_core.lean import PROOF_FILE, theorem_commands
from srbl_core.source_replay import module_pins, prepare, replay


class ReplayTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        env = patch.dict(os.environ)
        env.start()
        self.addCleanup(env.stop)
        home = Path(temp.name)
        self.library = home / "my library"
        self.seed = self.library / "examples/fee-split/lean"
        self.cache = self.seed / ".lake/packages"
        (self.cache / "aeneas").mkdir(parents=True)
        (self.library / "aeneas-bridge").mkdir()
        (self.seed / "lean-toolchain").write_text("leanprover/lean4:test")
        write_json(self.seed / "lake-manifest.json", dict(packages=[
            dict(type="path", dir="../../../aeneas-bridge"),
            dict(type="git", name="aeneas", rev="pinned")]))
        self.lean = home / "first"
        self.out = home / "replay"
        (self.lean / "EndpointScan").mkdir(parents=True)
        (self.lean / "EndpointScan/Funs.lean").write_text("def f := 42")
        self.name = "Rule.test"
        self.expected = {self.name: hashlib.sha256(b"type").hexdigest()}
        (self.lean / PROOF_FILE).write_text(
            "import EndpointScan\n" + theorem_commands([self.name], True) + "\n#assert_module_standard_axioms\n")

    def test_prepare(self):
        prepare(self.lean, self.library)
        self.assertEqual(os.environ["GIT_ALLOW_PROTOCOL"], "file")
        self.assertEqual((self.lean / ".lake/packages").resolve(), self.cache)
        self.assertEqual((self.lean / "EndpointScan.lean").read_text(), "import EndpointScan.Funs\n")
        packages = json.loads((self.lean / "lake-manifest.json").read_bytes())["packages"]
        self.assertEqual((self.lean / packages[0]["dir"]).resolve(), self.library / "aeneas-bridge")
        self.assertEqual(packages[1]["rev"], "pinned")
        with self.assertRaisesRegex(CheckError, "fresh Lean project"):
            prepare(self.lean, self.library)

    def test_missing_cache(self):
        (self.cache / "aeneas").rmdir()
        with self.assertRaisesRegex(CheckError, "Missing pinned dependencies"):
            prepare(self.lean, self.library)
        self.assertFalse((self.lean / ".lake").exists())

    def build(self, argv, cwd, log, timeout):
        self.assertEqual(cwd, self.out)
        self.assertFalse((cwd / ".lake/build/stale.olean").exists())
        self.assertEqual((cwd / "EndpointScan/Funs.lean").read_text(), "def f := 42")
        if "lean" in argv:
            log.write_text("SRBL_THEOREM_TYPE " + json.dumps(dict(name=self.name, type="type")))

    def test_rebuild_ignores_first_cache(self):
        (self.lean / ".lake/build").mkdir(parents=True)
        (self.lean / ".lake/build/stale.olean").touch()
        with patch("srbl_core.source_replay.run", side_effect=self.build) as run:
            replay(self.lean, self.library, self.out, self.name, self.expected)
        self.assertEqual([call.args[0] for call in run.call_args_list],
                         [["lake", "build", "EndpointScan"], ["lake", "env", "lean", PROOF_FILE]])

    def test_changed_type(self):
        with patch("srbl_core.source_replay.run", side_effect=self.build):
            with self.assertRaisesRegex(CheckError, "theorem type changed"):
                replay(self.lean, self.library, self.out, self.name, {self.name: "a" * 64})

    def test_nested_modules_preserve_names_and_exclude_build_products(self):
        for n, folder in enumerate(("Ledger", "Vault")):
            helper = self.lean / "EndpointScan" / folder / "Amounts"
            helper.mkdir(parents=True)
            (helper / "Funs.lean").write_text(f"def {folder}.value := {n}")
            (helper / "Funs.olean").touch()
        pins = module_pins(self.lean)
        self.assertEqual(set(pins), {"Funs.lean", "Ledger/Amounts/Funs.lean", "Vault/Amounts/Funs.lean"})
        with patch("srbl_core.source_replay.run", side_effect=self.build):
            replay(self.lean, self.library, self.out, self.name, self.expected)
        self.assertEqual(module_pins(self.out), pins)
        self.assertFalse(list((self.out / "EndpointScan").rglob("*.olean")))

    def test_new_helper_during_replay(self):
        def changed(*args, **kwargs):
            self.build(*args, **kwargs)
            helper = self.out / "EndpointScan" / "Nested" / "Extra.lean"
            helper.parent.mkdir(exist_ok=True)
            helper.write_text("def extra := 1")
        with patch("srbl_core.source_replay.run", side_effect=changed):
            with self.assertRaisesRegex(CheckError, "sources changed"):
                replay(self.lean, self.library, self.out, self.name, self.expected)

    def test_linked_helper_tree_rejected(self):
        (self.lean / "EndpointScan" / "Other").symlink_to(self.seed, target_is_directory=True)
        with self.assertRaisesRegex(CheckError, "linked entry"):
            module_pins(self.lean)

    def test_missing_audit(self):
        (self.lean / PROOF_FILE).write_text("import EndpointScan\n")
        with self.assertRaisesRegex(CheckError, "module audit"):
            replay(self.lean, self.library, self.out, self.name, self.expected)

    def test_change_during_replay(self):
        def changed(*args, **kwargs):
            self.build(*args, **kwargs)
            (self.lean / "EndpointScan/Funs.lean").write_text("def f := 123")
        with patch("srbl_core.source_replay.run", side_effect=changed):
            with self.assertRaisesRegex(CheckError, "sources changed"):
                replay(self.lean, self.library, self.out, self.name, self.expected)
