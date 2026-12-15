import tempfile
import unittest
from pathlib import Path

from srbl_core import sdk_versions


def lock(*packages):
    blocks = ["version = 4", ""]
    for name, version, source, deps in packages:
        blocks.append("[[package]]")
        blocks.append(f'name = "{name}"')
        blocks.append(f'version = "{version}"')
        if source:
            blocks.append(f'source = "{source}"')
        if deps:
            blocks.append("dependencies = [")
            blocks.extend(f' "{d}",' for d in deps)
            blocks.append("]")
        blocks.append("")
    return "\n".join(blocks)


REG = "registry+https://github.com/rust-lang/crates.io-index"


def workspace(sdk, host, extra=()):
    return lock(
        ("pool", "0.1.0", None, ["common", "soroban-sdk"]),
        ("common", "0.1.0", None, ["soroban-sdk"]),
        ("soroban-sdk", sdk, REG, ["soroban-env-host", "soroban-env-guest"]),
        ("soroban-env-host", host, REG, []),
        ("soroban-env-guest", host, REG, []),
        *extra)


class DetectionTest(unittest.TestCase):
    def detect(self, text, package="pool"):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "Cargo.lock"
            path.write_text(text)
            return sdk_versions.detect(path, package)

    def test_reachable_versions(self):
        row = self.detect(workspace("20.5.0", "20.3.0"))
        self.assertEqual((row["sdk"], row["host"], row["guest"]), (["20.5.0"], ["20.3.0"], ["20.3.0"]))

    def test_disambiguated_dependencies(self):
        text = lock(
            ("pool", "0.1.0", None, ["soroban-sdk 22.0.7"]),
            ("other", "0.1.0", None, ["soroban-sdk 30.0.0"]),
            ("soroban-sdk", "22.0.7", REG, ["soroban-env-host 22.1.3"]),
            ("soroban-sdk", "30.0.0", REG, ["soroban-env-host 30.0.1"]),
            ("soroban-env-host", "22.1.3", REG, []),
            ("soroban-env-host", "30.0.1", REG, []))
        row = self.detect(text)
        self.assertEqual((row["sdk"], row["host"]), (["22.0.7"], ["22.1.3"]))
        self.assertEqual(self.detect(text, "other")["sdk"], ["30.0.0"])

    def test_missing_package(self):
        row = self.detect(workspace("30.0.0", "30.0.1"), "absent")
        self.assertEqual(row["sdk"], [])
        self.assertTrue(row["diagnostics"])


class SelectionTest(unittest.TestCase):
    def select(self, sdk, host, toolchains=("1.86.0-x86_64-unknown-linux-gnu", "1.98.1-x86_64-unknown-linux-gnu", "1.99.1", "1.100.0")):
        return sdk_versions.select(dict(sdk=sdk, host=host, guest=host), list(toolchains))

    def test_modeled(self):
        for host in ("30.0.0", "30.0.1"):
            row = self.select(["30.0.0"], [host])
            self.assertEqual(row["semantics"], "modeled")
            self.assertIsNone(row["assumption"])
            self.assertEqual(row["toolchain"]["rustc"], "1.100")
            self.assertEqual(row["toolchain"]["applied"], "1.100.0")

    def test_substituted_lines_carry_an_explicit_assumption(self):
        for sdk, host, rustc in (("20.5.0", "20.3.0", "1.86.0"), ("22.0.7", "22.1.3", "1.86.0"),
                                 ("26.1.1", "26.1.4", "1.98.1"), ("28.0.0", "28.0.2", "1.99.1")):
            row = self.select([sdk], [host])
            self.assertEqual(row["semantics"], "substituted")
            self.assertEqual(row["toolchain"]["rustc"], rustc)
            self.assertTrue(row["toolchain"]["installed"])
            self.assertTrue(row["toolchain"]["verified"])
            self.assertIn(f"SDK {sdk} semantics not modeled", row["assumption"])
            self.assertIn("SDK 30", row["assumption"])

    def test_sdk30_with_other_host_is_not_modeled(self):
        row = self.select(["30.0.0"], ["29.0.1"])
        self.assertEqual(row["semantics"], "substituted")
        self.assertIn("differs from the modeled", row["reason"])

    def test_unverified_patch_on_known_line(self):
        row = self.select(["28.0.1"], ["28.0.2"])
        self.assertEqual(row["semantics"], "substituted")
        self.assertFalse(row["toolchain"]["verified"])

    def test_unsupported(self):
        for sdk in (["29.0.1"], ["22.0.7", "30.0.0"], []):
            row = self.select(sdk, ["29.0.1"])
            self.assertEqual(row["semantics"], "unsupported")
            self.assertIsNone(row["toolchain"])
            self.assertIn("unsupported", row["assumption"])

    def test_missing_toolchain(self):
        row = self.select(["20.5.0"], ["20.3.0"], toolchains=["stable"])
        self.assertFalse(row["toolchain"]["installed"])

    def test_toolchain_resolves_by_version(self):
        tc = {"nightly": "rustc 1.100.0-nightly (abc 2026-09-16)", "stable": "rustc 1.100.1 (20ddd0171 2026-11-25)",
              "1.86.0-x86_64-unknown-linux-gnu": "rustc 1.86.0 (05f9846f8 2025-03-31)"}
        self.assertEqual(sdk_versions.resolve_toolchain("1.100", tc), "stable")
        self.assertEqual(sdk_versions.resolve_toolchain("1.86.0", tc), "1.86.0-x86_64-unknown-linux-gnu")
        self.assertIsNone(sdk_versions.resolve_toolchain("1.99.1", tc))
        self.assertIsNone(sdk_versions.resolve_toolchain("1.10", {"stable": "rustc 1.100.1 (x y)"}))
        self.assertIsNone(sdk_versions.resolve_toolchain("1.100", {"nightly": "rustc 1.100.0-nightly (x y)"}))

    def test_toolchain_context_restores_environment(self):
        import os
        before = os.environ.get("RUSTUP_TOOLCHAIN")
        with sdk_versions.toolchain("1.86.0"):
            self.assertEqual(os.environ["RUSTUP_TOOLCHAIN"], "1.86.0")
        self.assertEqual(os.environ.get("RUSTUP_TOOLCHAIN"), before)
        with sdk_versions.toolchain(None):
            self.assertEqual(os.environ.get("RUSTUP_TOOLCHAIN"), before)

    def test_build_env_overrides(self):
        env = sdk_versions.build_env(None, override="1.86.0")
        self.assertEqual(env["RUSTUP_TOOLCHAIN"], "1.86.0")


class AnnotationTest(unittest.TestCase):
    def test_every_affected_claim_carries_the_disposition(self):
        old = sdk_versions.select(dict(sdk=["20.5.0"], host=["20.3.0"]), ["1.86.0"])
        new = sdk_versions.select(dict(sdk=["30.0.0"], host=["30.0.1"]), ["1.100.0"])
        scan = {"packages": {"amm": {"sdk_selection": old, "toolchain_applied": "1.86.0"},
                             "vault": {"sdk_selection": new, "toolchain_applied": "1.100.0"}}}
        report = {"assumptions": [], "obligations": [
            {"id": "a", "entrypoints": ["amm::swap"], "assumptions": []},
            {"id": "b", "entrypoints": ["vault::deposit"], "assumptions": []}],
            "repository": {"inferences": [{"id": "c", "entrypoints": ["amm::join"]}]}}
        data = sdk_versions.annotate(report, scan)
        self.assertEqual(data["packages"]["amm"]["semantics"], "substituted")
        a, b = report["obligations"]
        self.assertIn(old["assumption"], a["assumptions"])
        self.assertEqual(a["sdk_semantics"], [dict(package="amm", sdk=["20.5.0"], semantics="substituted")])
        self.assertNotIn(old["assumption"], b["assumptions"])
        self.assertEqual(b["sdk_semantics"][0]["semantics"], "modeled")
        self.assertIn(old["assumption"], report["repository"]["inferences"][0]["assumptions"])
        self.assertIn(old["assumption"], report["assumptions"])
        self.assertIn(sdk_versions.HOST_ASSUMPTION, report["assumptions"])


if __name__ == "__main__":
    unittest.main()
