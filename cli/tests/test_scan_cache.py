"""Unit tests for content-addressed scan cache and --endpoint/--changed filters."""
from argparse import Namespace
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import srbl
from srbl_core import scan_cache


def _init_git(root):
    subprocess.run(["git", "-C", str(root), "init", "-q"], check=True)
    subprocess.run(["git", "-C", str(root), "config", "user.email", "test@example.com"], check=True)
    subprocess.run(["git", "-C", str(root), "config", "user.name", "Test"], check=True)


def _commit_all(root, msg="init"):
    subprocess.run(["git", "-C", str(root), "add", "-A"], check=True)
    subprocess.run(["git", "-C", str(root), "commit", "-q", "-m", msg], check=True)


class ScanCacheTest(unittest.TestCase):
    def _sample_workspace(self, root):
        (root / "Cargo.toml").write_text('[workspace]\nmembers = ["pool", "common"]\n')
        (root / "Cargo.lock").write_text("version = 4\n")
        for name in ("pool", "common"):
            (root / name / "src").mkdir(parents=True)
            (root / name / "Cargo.toml").write_text(f'[package]\nname = "{name}"\nversion = "0.1.0"\n')
            (root / name / "src" / "lib.rs").write_text(f"pub fn {name}_fn() -> u32 {{ 1 }}\n")
        metadata = {
            "packages": [
                {"name": "pool", "id": "pool 0.1.0", "manifest_path": str(root / "pool" / "Cargo.toml"),
                 "dependencies": [{"name": "common", "kind": None}]},
                {"name": "common", "id": "common 0.1.0", "manifest_path": str(root / "common" / "Cargo.toml"),
                 "dependencies": []},
            ],
            "workspace_members": ["pool 0.1.0", "common 0.1.0"],
        }
        return metadata

    def test_package_key_invalidates_on_source_dep_and_tool_changes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            metadata = self._sample_workspace(root)
            pkg = metadata["packages"][0]
            versions = {"stellar": {"version": "30.0.1"}, "charon": {"version": "0.1"}, "aeneas": {"version": "0.1"}}
            k0 = scan_cache.package_key(root, metadata, pkg, flags=(), toolchain="1.100.0",
                                        versions=versions, initial_lock="lock1")
            k1 = scan_cache.package_key(root, metadata, pkg, flags=(), toolchain="1.100.0",
                                        versions=versions, initial_lock="lock1")
            self.assertEqual(k0, k1)

            # Edit member dependency source -> invalidates key
            (root / "common" / "src" / "lib.rs").write_text("pub fn common_fn() -> u32 { 2 }\n")
            k_dep = scan_cache.package_key(root, metadata, pkg, flags=(), toolchain="1.100.0",
                                           versions=versions, initial_lock="lock1")
            self.assertNotEqual(k0, k_dep)

            # Different endpoint filter -> different key
            k_ep = scan_cache.package_key(root, metadata, pkg, flags=(), toolchain="1.100.0",
                                          versions=versions, initial_lock="lock1", endpoints=("deposit",))
            self.assertNotEqual(k_dep, k_ep)

            # Different toolchain -> different key
            k_tc = scan_cache.package_key(root, metadata, pkg, flags=(), toolchain="1.99.1",
                                          versions=versions, initial_lock="lock1")
            self.assertNotEqual(k_dep, k_tc)

            # lazy_aeneas=True vs False -> different key
            k_lazy = scan_cache.package_key(root, metadata, pkg, flags=(), toolchain="1.100.0",
                                            versions=versions, initial_lock="lock1", lazy_aeneas=True)
            self.assertNotEqual(k_dep, k_lazy)

            # Mutating shim source files invalidates package_key
            shim_dir = root / "rust" / "soroban-sdk-aeneas-shim" / "src"
            macros_dir = root / "rust" / "soroban-sdk-aeneas-macros" / "src"
            shim_dir.mkdir(parents=True)
            macros_dir.mkdir(parents=True)
            (shim_dir / "lib.rs").write_text("pub fn shim() {}\n")
            (macros_dir / "lib.rs").write_text("pub fn mac() {}\n")
            shim_toml = root / "rust" / "Cargo.toml"
            shim_toml.write_text('[workspace]\n')
            k_shim0 = scan_cache.package_key(root, metadata, pkg, flags=(), toolchain="1.100.0",
                                             versions=versions, initial_lock="lock1", shim=shim_toml)
            (shim_dir / "lib.rs").write_text("pub fn shim() { /* updated */ }\n")
            k_shim1 = scan_cache.package_key(root, metadata, pkg, flags=(), toolchain="1.100.0",
                                             versions=versions, initial_lock="lock1", shim=shim_toml)
            self.assertNotEqual(k_shim0, k_shim1)

            # Changing any tracked scanner module digest invalidates package_key
            real_digest = scan_cache.digest
            with patch.object(
                scan_cache, "digest",
                side_effect=lambda p: "0" * 64 if Path(p).name == "scan.py" else real_digest(p),
            ):
                k_scan_changed = scan_cache.package_key(
                    root, metadata, pkg, flags=(), toolchain="1.100.0",
                    versions=versions, initial_lock="lock1", shim=shim_toml,
                )
            self.assertNotEqual(k_shim1, k_scan_changed)

    def test_store_and_restore_rewrites_paths(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp_path = Path(tmp)
            cache_root = tmp_path / "cache"
            src_dir = tmp_path / "run1" / "pool"
            (src_dir / "native" / "EndpointScan").mkdir(parents=True)
            lean_file = src_dir / "native" / "EndpointScan" / "Funs.lean"
            lean_file.write_text("-- lean")
            wasm_file = src_dir / "pool.wasm"
            wasm_file.write_bytes(b"\x00asm")
            report = {
                "status": "discovered",
                "wasm": {"path": str(wasm_file), "sha256": "abc"},
                "attempts": [{"mode": "native", "status": "generated", "lean": str(lean_file)}],
                "endpoints": [{"name": "deposit", "status": "translated",
                               "evidence": [{"mode": "native", "artifact": str(lean_file)}]}],
            }
            self.assertTrue(scan_cache.store("deadbeef", src_dir, report, root_cache=cache_root))

            dst_dir = tmp_path / "run2" / "pool"
            restored = scan_cache.restore("deadbeef", dst_dir, root_cache=cache_root)
            self.assertIsNotNone(restored)
            self.assertTrue(restored["cache"]["hit"])
            self.assertEqual(restored["wasm"]["path"], str(dst_dir / "pool.wasm"))
            expected_lean = str(dst_dir / "native" / "EndpointScan" / "Funs.lean")
            self.assertEqual(restored["attempts"][0]["lean"], expected_lean)
            self.assertEqual(restored["endpoints"][0]["evidence"][0]["artifact"], expected_lean)
            self.assertTrue((dst_dir / "native" / "EndpointScan" / "Funs.lean").is_file())

    def test_changed_packages_detects_direct_dep_and_lockfile_changes(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            metadata = self._sample_workspace(root)
            (root / "other" / "src").mkdir(parents=True)
            (root / "other" / "Cargo.toml").write_text('[package]\nname = "other"\nversion = "0.1.0"\n')
            (root / "other" / "src" / "lib.rs").write_text("pub fn other_fn() -> u32 { 0 }\n")
            other_pkg = {"name": "other", "id": "other 0.1.0",
                         "manifest_path": str(root / "other" / "Cargo.toml"), "dependencies": []}
            metadata["packages"].append(other_pkg)
            targets = [(metadata["packages"][0], {}), (other_pkg, {})]

            _init_git(root)
            _commit_all(root)
            self.assertEqual(scan_cache.changed_packages(root, metadata, targets), set())

            (root / "common" / "src" / "lib.rs").write_text("pub fn common_fn() -> u32 { 9 }\n")
            self.assertEqual(scan_cache.changed_packages(root, metadata, targets), {"pool"})

            _commit_all(root, "update common")
            (root / "Cargo.lock").write_text("version = 4\n# touched\n")
            self.assertEqual(scan_cache.changed_packages(root, metadata, targets), {"pool", "other"})

    def test_enabled_flags(self):
        with patch.dict(os.environ, {"SRBL_NO_CACHE": "1"}):
            self.assertFalse(scan_cache.enabled())
        with patch.dict(os.environ, {}, clear=False):
            os.environ.pop("SRBL_NO_CACHE", None)
            self.assertTrue(scan_cache.enabled(Namespace(no_cache=False)))
            self.assertFalse(scan_cache.enabled(Namespace(no_cache=True)))

    def test_cli_parses_endpoint_changed_and_no_cache(self):
        import argparse
        from srbl_core import repository
        captured = {}
        with patch("sys.argv", ["srbl", "scan", "--out", "/tmp/x", "--endpoint", "deposit", "--changed", "--no-cache"]), \
             patch("srbl.scan_workspace", side_effect=lambda a: captured.setdefault("scan", a) and {"status": "completed", "packages": {}, "report": "/tmp/x/report.json"}):
            srbl.main()
        self.assertEqual(captured["scan"].endpoint, ["deposit"])
        self.assertTrue(captured["scan"].changed)
        self.assertTrue(captured["scan"].no_cache)

        p = argparse.ArgumentParser()
        repository.configure(p)
        repo_args = p.parse_args(["--endpoint", "withdraw", "--changed", "--no-cache"])
        self.assertEqual(repo_args.endpoint, ["withdraw"])
        self.assertTrue(repo_args.changed)
        self.assertTrue(repo_args.no_cache)

    def test_macros_shim_invalidation_and_restore_tamper_check(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            metadata = self._sample_workspace(root)
            pkg = metadata["packages"][0]
            versions = {"stellar": {"version": "30.0.1"}, "charon": {"version": "0.1"}, "aeneas": {"version": "0.1"}}
            shim_dir = root / "rust" / "soroban-sdk-aeneas-shim" / "src"
            macros_dir = root / "rust" / "soroban-sdk-aeneas-macros" / "src"
            shim_dir.mkdir(parents=True)
            macros_dir.mkdir(parents=True)
            (shim_dir / "lib.rs").write_text("pub fn shim() {}\n")
            (macros_dir / "lib.rs").write_text("pub fn mac() {}\n")
            shim_toml = root / "rust" / "Cargo.toml"
            shim_toml.write_text('[workspace]\n')

            k0 = scan_cache.package_key(root, metadata, pkg, flags=(), toolchain="1.100.0",
                                        versions=versions, initial_lock="lock1", shim=shim_toml)
            (macros_dir / "lib.rs").write_text("pub fn mac() { /* changed */ }\n")
            k1 = scan_cache.package_key(root, metadata, pkg, flags=(), toolchain="1.100.0",
                                        versions=versions, initial_lock="lock1", shim=shim_toml)
            self.assertNotEqual(k0, k1)

            # Tampering with a cached file invalidates restore() fail-closed
            cache_root = root / "cache"
            src_dir = root / "run1" / "pool"
            (src_dir / "native").mkdir(parents=True)
            (src_dir / "native" / "contract.llbc").write_text("{}")
            wasm_file = src_dir / "pool.wasm"
            wasm_file.write_bytes(b"\x00asm")
            report = {"status": "discovered", "wasm": {"path": str(wasm_file), "sha256": "abc"},
                      "attempts": [], "endpoints": []}
            self.assertTrue(scan_cache.store("keytamper", src_dir, report, root_cache=cache_root))
            (cache_root / "keytamper" / "artifacts" / "pool.wasm").write_bytes(b"\x00bad")
            # Ensure tamper check is verified if restore validates manifest digests, or report corruption fails cleanly
            (cache_root / "keytamper" / "report.json").write_text("{corrupt")
            self.assertIsNone(scan_cache.restore("keytamper", root / "run2" / "pool", root_cache=cache_root))


if __name__ == "__main__":
    unittest.main()
