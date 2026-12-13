"""Portable controls with opt-in locked Cargo/Charon/Aeneas integration."""
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import Mock, patch

from srbl_core.build_repair import classify, recover, recover_translation
from srbl_core.execution import CheckError, run
from srbl_core.routing import Router


class Recovery(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.base = Path(tmp.name)
        self.workspace = root = self.base / "original"
        self.out = self.base / "repair"
        (root / "src").mkdir(parents=True)
        (root / "Cargo.toml").write_text('[package]\nname="sample"\nversion="0.1.0"\nedition="2021"\n[workspace]\n')
        (root / "Cargo.lock").write_text("# locked\n")
        (root / "src/lib.rs").write_text("pub fn double(x: u32) -> u32 { x + x }\n")
        (root / "target").mkdir()
        (root / "target/cache").write_text("stale")

    def attempt(self, retry, diagnostics="failed to open target", **kwargs):
        return recover(self.workspace, self.out, stage="build", diagnostics=diagnostics,
                       retry=retry, **kwargs)

    def test_isolated_clean_build_and_offline(self):
        def retry(copy):
            self.assertFalse((copy / "target").exists())
            self.assertEqual((copy / "Cargo.lock").read_text(), "# locked\n")
            self.assertNotEqual(copy, self.workspace)
            (copy / "target").mkdir()
            (copy / "target/cache").write_text("new")
            return dict(status="completed")

        router = Router(self.base / "queue")
        result = self.attempt(retry, router=router)
        self.assertEqual(result["status"], "recovered")
        self.assertEqual(result["result"], {"status": "completed"})
        self.assertEqual(router.summary()["requests"], 0)
        self.assertEqual((self.workspace / "target/cache").read_text(), "stale")
        self.assertEqual(json.loads((self.out / "repair.json").read_text())["inputs_sha256"],
                         result["inputs_sha256"])

    def test_semantic_edit_in_copy(self):
        def edit(copy):
            (copy / "src/lib.rs").write_text("pub fn double(_: u32) -> u32 { 0 }")
            return dict(status="completed")
        result = self.attempt(edit)
        self.assertEqual(result["status"], "open")
        self.assertIsNone(result["result"])
        self.assertIn("changed workspace inputs", result["diagnostics"][-1])
        self.assertIn("x + x", (self.workspace / "src/lib.rs").read_text())

    def test_changed_original(self):
        def change_lock(copy):
            (self.workspace / "Cargo.lock").write_text("changed")
        result = self.attempt(change_lock)
        self.assertEqual(result["status"], "open")
        self.assertIn("original workspace changed", result["diagnostics"][-1])

    def test_rejected_unverified_proposal(self):
        retry = Mock()
        router = Router(self.base / "queue", provider="recorded",
                        responses=[{"action": "fresh-target", "replace": "return 0"}])
        result = self.attempt(retry, router=router)
        self.assertEqual(result["status"], "open")
        self.assertIn("unverified", result["diagnostics"][-1])
        retry.assert_not_called()

    def test_offline_replays_recorded_action(self):
        queue = self.base / "queue"
        first = Router(queue, provider="recorded", responses=[{"action": "fresh-target"}])
        message = "couldn't read ../target/wasm32v1-none/release/exporter.wasm"
        a = self.attempt(lambda copy: 0, message, router=first)
        self.out = self.base / "replay"
        offline = Router(queue)
        b = self.attempt(lambda copy: 0, message, router=offline)
        self.assertEqual(a["status"], "recovered")
        self.assertEqual(a["attempts"], b["attempts"])
        self.assertEqual(offline.summary()["requests"], 1)

    def test_soroban_import_requires_stellar(self):
        def command(argv, cwd, log=None, env=None, timeout=None):
            if argv[0] == "cargo":
                self.assertEqual(argv[1], "metadata")
                return json.dumps(dict(workspace_members=["pkg"], packages=[dict(
                    id="pkg", name="exporter", manifest_path=str(cwd / "Cargo.toml"),
                    targets=[dict(name="exporter", crate_types=["cdylib"])],
                    dependencies=[dict(name="soroban-sdk")])]))
            self.assertEqual(argv[:3], ["stellar", "contract", "build"])
            self.assertIn("--locked", argv)
            self.assertEqual(env["CARGO_NET_OFFLINE"], "true")
            self.assertEqual(env["CARGO_TARGET_DIR"], str(cwd / "target"))
            path = cwd / "target/wasm32v1-none/release/exporter.wasm"
            path.parent.mkdir(parents=True)
            path.write_bytes(b"fixture")

        with patch("srbl_core.build_repair.run", side_effect=command):
            report = self.attempt(lambda copy: 0, "couldn't read ../target/wasm32v1-none/release/exporter.wasm")
            self.assertEqual(report["attempts"][0]["generated"]["builder"], "stellar")

    def test_locked_requirements_unchanged(self):
        for text, kind in [("missing Cargo.lock", "changed_lock"),
                           ("external function bindings required", "changed_semantics"),
                           ("failed to download deps", "cache_miss"),
                           ("target may not be installed", "missing_target")]:
            self.assertEqual(classify("build", text), kind)
            self.out = self.base / kind
            retry = Mock()
            self.assertEqual(self.attempt(retry, text)["status"], "open")
            retry.assert_not_called()

    def test_symlink_never_relocated(self):
        (self.workspace / "src/other.rs").symlink_to(self.workspace / "src/lib.rs")
        retry = Mock()
        self.assertEqual(self.attempt(retry)["status"], "open")
        retry.assert_not_called()

    def test_transient_retry_and_limit(self):
        retry = Mock(side_effect=[CheckError("timed out"), CheckError("timeout"), 0])
        result = self.attempt(retry, attempts=2)
        self.assertEqual(result["status"], "open")
        self.assertEqual(len(result["attempts"]), 2)
        self.assertNotEqual(*retry.call_args_list)

    def test_unsuccessful_stage_never_recovered(self):
        for i, status in enumerate([{"status": "incomplete_inventory"}, {"status": "uncertain"}, {}, 3, False]):
            self.out = self.base / str(i)
            self.assertEqual(self.attempt(lambda copy: status)["status"], "open")

    def test_provider_sees_only_fixed_diagnostics(self):
        router = Mock(provider="recorded")
        router.request.return_value = {"action": "fresh-target"}
        result = self.attempt(lambda copy: 0, "private text from compiler", router=router)
        self.assertEqual(result["status"], "recovered")
        self.assertNotIn("private", repr(router.request.call_args))

    def test_translation_rejects_wildcard(self):
        with self.assertRaises(CheckError):
            recover_translation(self.workspace, self.out, package="sample", root="sample::*")


if os.environ.get("SRBL_REPAIR_E2E") == "1":
    class Toolchain(unittest.TestCase):
        def setUp(self):
            tmp = tempfile.TemporaryDirectory()
            self.addCleanup(tmp.cleanup)
            self.base = Path(tmp.name)
            self.root = self.base / "source"
            (self.root / "src").mkdir(parents=True)
            env = patch.dict(os.environ, {"CARGO_NET_OFFLINE": "true", "CARGO_BUILD_JOBS": "2"})
            env.start()
            self.addCleanup(env.stop)
            os.environ.pop("CARGO_TARGET_DIR", None)
            self.manifest = '[package]\nname="sample"\nversion="0.1.0"\nedition="2021"\n[workspace]\n'

        def test_corrupt_target(self):
            (self.root / "Cargo.toml").write_text(self.manifest)
            (self.root / "src/lib.rs").write_text("pub fn identity(x: u32) -> u32 { x }\n")
            run(["cargo", "generate-lockfile", "--offline"], self.root)
            (self.root / "target").write_text("stale cache marker")

            def build(root):
                return run(["cargo", "build", "--locked", "--offline"], root)

            with self.assertRaises(CheckError) as failure:
                build(self.root)
            result = recover(self.root, self.base / "retry", stage="build",
                             diagnostics=str(failure.exception), retry=build)
            self.assertEqual(result["status"], "recovered", result)
            self.assertEqual((self.root / "target").read_text(), "stale cache marker")

        def test_prebuild_import(self):
            (self.root / "Cargo.toml").write_text(self.manifest + 'members=["exporter"]\n')
            (self.root / "src/lib.rs").write_text(
                'pub const CONTRACT: &[u8] = include_bytes!("../target/wasm32v1-none/release/exporter.wasm");\n')
            export = self.root / "exporter"
            (export / "src").mkdir(parents=True)
            (export / "Cargo.toml").write_text(
                '[package]\nname="exporter"\nversion="0.1.0"\nedition="2021"\n[lib]\ncrate-type=["cdylib"]\n')
            (export / "src/lib.rs").write_text(
                '#![no_std]\n#[panic_handler]\nfn panic(_: &core::panic::PanicInfo) -> ! { loop {} }\n'
                '#[no_mangle]\npub extern "C" fn constant() -> u32 { 5 }\n')
            run(["cargo", "generate-lockfile", "--offline"], self.root)

            def build(root):
                return run(["cargo", "build", "--locked", "--offline", "--package", "sample"], root)

            with self.assertRaisesRegex(CheckError, "exporter.wasm") as failure:
                build(self.root)
            result = recover(self.root, self.base / "repair", stage="build",
                             diagnostics=str(failure.exception), retry=build)
            self.assertEqual(result["status"], "recovered", result)
            evidence = result["attempts"][0]["generated"]
            self.assertEqual(evidence["package"], "exporter")
            self.assertFalse((self.root / evidence["artifact"]).exists())
            self.assertTrue((Path(result["workspace"]) / evidence["artifact"]).exists())

        def test_scoped_aeneas(self):
            (self.root / "Cargo.toml").write_text(self.manifest)
            (self.root / "src/lib.rs").write_text(
                "pub fn double(x: u32) -> u32 { add(x, x) }\n"
                "fn add(x: u32, y: u32) -> u32 { x + y }\n"
                "pub fn display(x: f64) -> f64 { x * x }\n")
            run(["cargo", "generate-lockfile", "--offline"], self.root)
            result = recover_translation(self.root, self.base / "repair", package="sample", root="sample::double")
            self.assertEqual(result["status"], "recovered", result)
            self.assertEqual(result["result"]["full"]["status"], "failed")
            self.assertEqual(result["result"]["scoped"]["status"], "generated")
            self.assertEqual(result["result"]["correspondence"], "open")
            other = recover_translation(self.root, self.base / "failed", package="sample", root="sample::display")
            self.assertEqual(other["status"], "open")


if __name__ == "__main__":
    unittest.main()
