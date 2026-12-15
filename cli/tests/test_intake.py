"""Workspace intake regressions. Set SRBL_INTAKE_OUT to exercise an installed wheel."""
import json
import os
from argparse import Namespace
from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import project, scan
from srbl_core.execution import CheckError


def snapshot(root):
    return {str(p.relative_to(root)): sha256(p.read_bytes()).hexdigest()
            for p in root.rglob("*") if p.is_file() and "target" not in p.relative_to(root).parts}


def write_contract(root):
    (root / "src").mkdir(parents=True)
    (root / "Cargo.toml").write_text("""[package]
name = "receipt-ledger"
version = "1.0.0"
edition = "2021"
[lib]
crate-type = ["cdylib", "rlib"]
[features]
default = ["hold"]
hold = []
posted = []
""")
    (root / "src/lib.rs").touch()


class IntakeTests(unittest.TestCase):
    def test_feature_selection(self):
        names = {"a", "b"}
        self.assertEqual(project.feature_selection(Namespace(features="shared, b/beta a/live"), names),
                         {"a": ["--features", "live,shared"], "b": ["--features", "beta,shared"]})
        for args in [Namespace(features="unknown/foo"), Namespace(features="foo", all_features=True),
                     Namespace(all_features=True, no_default_features=True)]:
            with self.assertRaises(CheckError):
                project.feature_selection(args, names)

    def test_locked_resolution_and_failed_packages(self):
        with tempfile.TemporaryDirectory() as folder, patch.object(scan, "doctor", return_value={}), \
                patch.object(scan, "scan_stage") as build:
            directory = Path(folder)
            root = directory / "warehouse"
            member = root / "orders"
            write_contract(member)
            (root / "Cargo.toml").write_text('[workspace]\nmembers = ["orders"]\nresolver = "2"\n')
            def inspect(name, **kwargs):
                before = snapshot(root)
                result = scan.scan_workspace(Namespace(workspace=member, package=[], out=directory / name,
                                                       timeout=30, adapter=[], soroban_lean=None, **kwargs))
                self.assertEqual(before, snapshot(root))
                self.assertEqual(result["package_counts"]["failed"], 1)
                return result["packages"]["receipt-ledger"]
            self.assertEqual(inspect("no-lock")["blockers"][0]["kind"], "lockfile")
            subprocess.run(["cargo", "generate-lockfile", "--offline"], cwd=root, check=True)
            self.assertEqual(inspect("unknown", features="typo")["blockers"][0]["kind"], "features")
            manifest = member / "Cargo.toml"
            manifest.write_text(manifest.read_text().replace("[lib]", '[lib]\nname = "settlement"'))
            self.assertEqual(inspect("alias")["blockers"][0]["kind"], "lib_name")
            manifest.write_text(manifest.read_text().replace("1.0.0", "1.1.0"))
            self.assertEqual(inspect("stale")["blockers"][0]["kind"], "lockfile")
            build.assert_not_called()

    def test_actionable_recovery(self):
        for text, kind in [("offline mode", "dependency_cache"), ("timed out", "timeout"),
                           ("couldn't read token.wasm", "generated_wasm")]:
            result = scan.blocker("build", text)
            self.assertEqual(result["kind"], kind)
            self.assertTrue(result["recovery"])


@unittest.skipUnless(os.environ.get("SRBL_INTAKE_OUT"), "requires primed installed CLI and new scratch path")
class WheelIntake(unittest.TestCase):
    def test_revised_standalone_and_workspace(self):
        out = Path(os.environ["SRBL_INTAKE_OUT"]).resolve()
        out.mkdir(parents=True)
        env = dict(os.environ, CARGO_NET_OFFLINE="true")
        env.pop("CARGO_TARGET_DIR", None)
        env.pop("PYTHONPATH", None)
        root = out / "invoice-reconciliation"
        write_contract(root)
        with (root / "Cargo.toml").open("a") as manifest:
            manifest.write('[profile.release]\noverflow-checks = true\n[dependencies]\nsoroban-sdk = "=28.0.0"\n')
        source = root / "src/lib.rs"
        source.write_text("""#![no_std]
use soroban_sdk::{contract, contractimpl};
#[contract]
pub struct Receipt;
#[cfg(all(feature = "posted", not(feature = "hold")))]
#[contractimpl]
impl Receipt {
    pub fn outstanding(total: u32, paid: u32) -> u32 {
        if total >= paid { total - paid } else { 0 }
    }
}
""")

        def start(revision, previous=None):
            subprocess.run(["cargo", "generate-lockfile", "--offline"], cwd=root, check=True, env=env)
            before = snapshot(root)
            previous_files = snapshot(previous) if previous else None
            folder = out / revision
            cmd = [os.environ.get("SRBL_BIN", "srbl"), "start", "--json", "--workspace", root,
                   "--features", "receipt-ledger/posted", "--no-default-features", "--out", folder]
            if previous:
                cmd.extend(["--previous", previous / "plan.json"])
            run = subprocess.run(cmd, cwd=out, env=env, capture_output=True, text=True)
            self.assertEqual(run.returncode, 3, run.stdout + run.stderr)
            self.assertEqual(snapshot(root), before)
            if previous:
                self.assertEqual(snapshot(previous), previous_files)
                self.assertTrue((folder / "changes.diff").read_text())
            report = json.loads((folder / "scan/report.json").read_text())
            row = report["packages"]["receipt-ledger"]
            self.assertEqual(row["project"]["features"], ["posted"])
            self.assertEqual(row["project"]["sdk"], ["28.0.0"])
            self.assertTrue((root / row["project"]["wasm"]).is_file())
            draft = json.loads((folder / "draft/receipt-ledger/srbl.json").read_text())
            self.assertEqual(draft["wasm"], row["project"]["wasm"])
            self.assertEqual(draft["contract"], row["project"]["contract"])
            self.assertEqual(report["counts"]["translated"], 1)
            return report

        self.assertEqual(start("single")["package_counts"]["discovered"], 1)
        member = root / "receipts"
        member.mkdir()
        (root / "src").rename(member / "src")
        (root / "Cargo.toml").rename(member / "Cargo.toml")
        source = member / "src/lib.rs"
        source.write_text(source.read_text().replace("outstanding", "amount_due"))
        (root / "Cargo.toml").write_text('[workspace]\nmembers = ["receipts", "debits"]\nresolver = "2"\n[profile.release]\noverflow-checks = true\n')
        broken = root / "debits"
        write_contract(broken)
        manifest = broken / "Cargo.toml"
        manifest.write_text(manifest.read_text().replace("receipt-ledger", "debit-ledger"))
        (broken / "src/lib.rs").write_text('compile_error!("missing input");\n')
        result = start("multi", out / "single")
        self.assertEqual(result["package_counts"], dict(members=2, contracts=2, selected=2, failed=1, discovered=1))
        self.assertEqual(result["packages"]["debit-ledger"]["blockers"][-1]["kind"], "standard_library")
        receipt = result["packages"]["receipt-ledger"]
        self.assertEqual(receipt["project"]["contract"], "receipts/Cargo.toml")
        self.assertEqual(receipt["endpoints"][0]["name"], "amount_due")
        self.assertTrue(receipt["endpoints"][0]["generated_roots"][0]["body_available"])


if __name__ == "__main__":
    unittest.main()
