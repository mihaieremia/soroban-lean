"""Portable controls for contractimport! build order and input pins."""
from hashlib import sha256
from pathlib import Path
import tempfile
import unittest

from srbl_core import contract_imports as ci
from srbl_core.execution import CheckError

TARGET = "../target/wasm32-unknown-unknown/release/"


class ContractImports(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "ws"
        self.root.mkdir()
        (self.root / "Cargo.toml").write_text('[workspace]\n[profile.release-with-logs]\ninherits = "release"\n')
        self.packages = []
        self.calls = []
        self.fail = set()
        self.compiler = {"release": "1.86.0", "commit-hash": "05f9846f893b09a1be1fc8560e33fc3c815cfecb",
                         "host": "x86_64-unknown-linux-gnu"}

    def rustc(self, root):
        self.assertEqual(root, self.root)
        return dict(self.compiler)

    def crate(self, name, files, cdylib=True):
        directory = self.root / name
        for rel, text in files.items():
            path = directory / "src" / rel
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(text)
        (directory / "src" / "lib.rs").touch()
        target = dict(name=name.replace("-", "_"), src_path=str(directory / "src/lib.rs"),
                      crate_types=["cdylib", "rlib"] if cdylib else ["rlib"])
        pkg = dict(id=name, name=name, manifest_path=str(directory / "Cargo.toml"), targets=[target])
        self.packages.append(pkg)
        return pkg, target

    def metadata(self):
        return dict(workspace_root=str(self.root), target_directory=str(self.root / "target"),
                    packages=self.packages, workspace_members=[p["id"] for p in self.packages])

    def build(self, stage, argv):
        """Stand in for cargo: write the member's artifact where Cargo would."""
        self.calls.append(argv)
        member = argv[argv.index("--package") + 1]
        if member in self.fail:
            return dict(status="failed", stage=stage, log=f"/logs/{stage}.log")
        triple = argv[argv.index("--target") + 1]
        profile = "release" if "--release" in argv else argv[argv.index("--profile") + 1] \
            if "--profile" in argv else "debug"
        out = self.root / "target" / triple / profile / (member.replace("-", "_") + ".wasm")
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_bytes(b"\0asm" + stage.encode())
        return dict(status="passed", stage=stage, log=f"/logs/{stage}.log")

    def chain(self):
        self.crate("vault-registry", {"lib.rs": "", "test.rs": (
            '#[cfg(test)] mod x { soroban_sdk::contractimport!(file = '
            '"../target/wasm32-unknown-unknown/optimized/vault.wasm"); }')})
        reserve = self.crate("reserve-guard", {"dependencies/vault_registry.rs": (
            'use soroban_sdk::contractimport;\n'
            f'contractimport!(file = "{TARGET}vault_registry.wasm");'),
            "dependencies/oracle.rs": 'contractimport!(file = "../oracle.wasm");'})
        vault = self.crate("vault", {"dependencies/reserve_guard.rs": (
            '// contractimport!(file = "../target/wasm32-unknown-unknown/release/fake.wasm");\n'
            'const S: &str = "contractimport!(file = \\"nope.wasm\\")";\n'
            f'contractimport!(file = "{TARGET}reserve_guard.wasm");')})
        (self.root / "oracle.wasm").write_bytes(b"\0asm-oracle")
        return vault, reserve

    def test_members_build_first_at_the_referenced_path_and_are_pinned(self):
        vault, _ = self.chain()
        stale = self.root / "target/wasm32-unknown-unknown/release/reserve_guard.wasm"
        stale.parent.mkdir(parents=True)
        stale.write_bytes(b"stale")
        cache = {}
        rows, failures = ci.prepare(self.metadata(), *vault, self.build, cache, self.rustc)
        self.assertEqual(failures, [])
        # Depth first: the import's own imports come before it; existing
        # artifacts are rebuilt, never trusted.
        self.assertEqual([c[c.index("--package") + 1] for c in self.calls], ["vault-registry", "reserve-guard"])
        self.assertEqual(self.calls[0][:3], ["cargo", "build", "--locked"])
        self.assertIn("--release", self.calls[0])
        self.assertEqual(self.calls[0][self.calls[0].index("--target") + 1], "wasm32-unknown-unknown")
        by_literal = {r["literal"]: r for r in rows}
        self.assertEqual(set(by_literal), {f"{TARGET}reserve_guard.wasm", f"{TARGET}vault_registry.wasm",
                                           "../oracle.wasm",
                                           "../target/wasm32-unknown-unknown/optimized/vault.wasm"})
        member = by_literal[f"{TARGET}reserve_guard.wasm"]
        self.assertEqual((member["kind"], member["member"], member["importer"]), ("workspace_member", "reserve-guard", "vault"))
        self.assertEqual(member["sha256"], sha256(stale.read_bytes()).hexdigest())
        self.assertNotEqual(stale.read_bytes(), b"stale")
        oracle = by_literal["../oracle.wasm"]
        self.assertEqual((oracle["kind"], oracle["sha256"]), ("workspace_file", sha256(b"\0asm-oracle").hexdigest()))
        optimized = by_literal["../target/wasm32-unknown-unknown/optimized/vault.wasm"]
        self.assertEqual(optimized["kind"], "not_a_cargo_output")
        self.assertNotIn("sha256", optimized)
        self.assertEqual(len(ci.explain(rows)), 1)
        ci.recheck(rows, self.root, self.rustc)
        stale.write_bytes(b"changed")
        with self.assertRaises(CheckError):
            ci.recheck(rows, self.root, self.rustc)
        # A second importer in the same scan reuses the member builds.
        self.calls.clear()
        reserve = next(p for p in self.packages if p["name"] == "reserve-guard")
        ci.prepare(self.metadata(), reserve, reserve["targets"][0], self.build, cache, self.rustc)
        self.assertEqual(self.calls, [])

    def test_rebuilt_pin_records_toolchain_and_goes_stale(self):
        vault, _ = self.chain()
        rows, _ = ci.prepare(self.metadata(), *vault, self.build, {}, self.rustc)
        member = next(r for r in rows if r.get("member") == "reserve-guard")
        self.assertEqual(member["build"]["toolchain"],
                         dict(rustc=self.compiler, target="wasm32-unknown-unknown", profile="release"))
        self.assertNotIn("build", next(r for r in rows if r["kind"] == "workspace_file"))
        ci.recheck(rows, self.root, self.rustc)
        self.compiler["release"] = "1.87.0"
        with self.assertRaisesRegex(CheckError, "stale: rebuilt with rustc 1.86.0"):
            ci.recheck(rows, self.root, self.rustc)

    def test_toolchain_reads_rustc_in_the_workspace(self):
        info = ci.toolchain(self.root)
        self.assertRegex(info["release"], r"^\d+\.\d+\.\d+")
        self.assertEqual(len(info["commit-hash"]), 40)

    def test_existing_unreproducible_file_is_hashed_and_marked(self):
        vault, _ = self.chain()
        optimized = self.root / "target/wasm32-unknown-unknown/optimized/vault.wasm"
        optimized.parent.mkdir(parents=True)
        optimized.write_bytes(b"old")
        rows, failures = ci.prepare(self.metadata(), *vault, self.build, {}, self.rustc)
        self.assertEqual(failures, [])
        row, = [r for r in rows if r["kind"] == "not_a_cargo_output"]
        self.assertEqual((row["origin"], row["sha256"]), ("unreproduced", sha256(b"old").hexdigest()))

    def test_failures_cycles_and_files_stay_visible(self):
        vault, _ = self.chain()
        self.fail.add("vault-registry")
        rows, failures = ci.prepare(self.metadata(), *vault, self.build, {}, self.rustc)
        self.assertEqual([r["member"] for r in failures], ["vault-registry"])
        self.assertEqual(failures[0]["build"]["log"], "/logs/import-vault-registry-wasm32-unknown-unknown-release.log")
        # reserve-guard still builds; its importer decides whether a failed input matters.
        self.assertEqual(len(self.calls), 2)

        self.packages.clear()
        a = self.crate("a", {"x.rs": f'contractimport!(file = "{TARGET}b.wasm");'})
        self.crate("b", {"x.rs": f'contractimport!(file = "{TARGET}a.wasm");'})
        _, failures = ci.prepare(self.metadata(), *a, self.build, {}, self.rustc)
        self.assertEqual([(r["kind"], r["detail"]) for r in failures], [("import_cycle", "a -> b -> a")])

        self.packages.clear()
        c = self.crate("c", {"x.rs": (
            'contractimport!(file = "../missing.wasm");\n'
            'contractimport!(file = "../../outside.wasm");\n'
            f'contractimport!(file = "{TARGET}unknown.wasm");\n'
            'contractimport!(file = "../target/x86_64-unknown-linux-gnu/release/c.wasm");\n'
            'contractimport!(file = concat!("a", ".wasm"));\n'
            f'contractimport!(file = "{TARGET[:-8]}release-with-logs/c.wasm");')})
        rows, failures = ci.prepare(self.metadata(), *c, self.build, {}, self.rustc)
        kinds = [r["kind"] for r in rows]
        self.assertEqual(kinds[:5], ["missing_file", "outside_workspace", "unknown_target_artifact",
                                     "unsupported_target", "unsupported_literal"])
        # A crate importing its own artifact, even under a declared profile, is a cycle.
        self.assertEqual(kinds[5], "import_cycle")
        self.assertEqual(len(ci.explain(rows)), 6)

    def test_custom_profile_command(self):
        row = dict(member="m", triple="wasm32v1-none", profile="release-with-logs")
        self.assertEqual(ci.build_command(row, self.root)[-2:], ["--profile", "release-with-logs"])
        self.assertNotIn("--release", ci.build_command(dict(row, profile="debug"), self.root))


if __name__ == "__main__":
    unittest.main()
