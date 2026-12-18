"""End-to-end tests for M3 cross-contract discovery, per-crate extraction, composed Lean proofs, and multi-contract replay."""

from pathlib import Path
import shutil
import tempfile
import unittest

from srbl_core import aeneas_module, cross_contract as cc, cross_contract_proofs as ccp, suite
from srbl_core.execution import CheckError, binaries

REPO = Path(__file__).resolve().parents[2]
CROSS_VAULT_FIXTURE = REPO / "cli/evals/fixtures/cross-vault"
CROSS_VAULT_LOCK = REPO / "cli/evals/fixtures/locks/cross-vault.lock"


def _tools_ready() -> bool:
    try:
        charon, aeneas = binaries()
    except CheckError:
        return False
    return (
        CROSS_VAULT_FIXTURE.is_dir()
        and CROSS_VAULT_LOCK.is_file()
        and shutil.which("cargo") is not None
        and Path(charon).exists()
        and Path(aeneas).exists()
        and shutil.which("lake") is not None
        and (REPO / ".lake/build/lib/lean/SorobanLean/ProofAudit.olean").is_file()
        and (REPO / "aeneas-bridge/.lake/build/lib/lean/SorobanLeanAeneas/CrossContract.olean").is_file()
    )


def _materialize_cross_vault(dest: Path, *, feature: str | None = None) -> Path:
    shutil.copytree(CROSS_VAULT_FIXTURE, dest)
    shutil.copyfile(CROSS_VAULT_LOCK, dest / "Cargo.lock")
    if feature == "bug-unchecked-try":
        lib = dest / "caller-vault/src/lib.rs"
        txt = lib.read_text()
        old = (
            '        #[cfg(not(feature = "bug-unchecked-try"))]\n'
            "        let deposited = match res {\n"
            "            Ok(Ok(v)) => v,\n"
            '            _ => panic!("pool deposit failed"),\n'
            "        };\n"
            '        #[cfg(feature = "bug-unchecked-try")]\n'
            "        let deposited = {\n"
            "            let _ = res;\n"
            "            amount\n"
            "        };\n"
        )
        assert old in txt
        lib.write_text(txt.replace(old, "        let deposited = {\n            let _ = res;\n            amount\n        };\n", 1))
    elif feature == "bug-unvalidated-callee":
        lib = dest / "caller-vault/src/lib.rs"
        txt = lib.read_text()
        old = (
            '        #[cfg(not(feature = "bug-unvalidated-callee"))]\n'
            "        assert!(pool == stored_pool);\n"
            '        #[cfg(feature = "bug-unvalidated-callee")]\n'
            "        let _ = stored_pool;\n"
        )
        assert old in txt
        lib.write_text(txt.replace(old, "        let _ = stored_pool;\n", 1))
    return dest


def _scan_report(ws: Path) -> dict:
    return {
        "workspace": str(ws),
        "packages": {
            "caller-vault": {
                "project": {
                    "manifest": "caller-vault/Cargo.toml",
                    "source": "caller-vault/src/lib.rs",
                    "features": [],
                    "feature_flags": [],
                },
                "endpoints": [
                    {"name": "initialize"},
                    {"name": "invested"},
                    {"name": "flash_count"},
                    {"name": "invest"},
                    {"name": "flash_swap"},
                ],
            },
            "callee-pool": {
                "project": {
                    "manifest": "callee-pool/Cargo.toml",
                    "source": "callee-pool/src/lib.rs",
                    "features": [],
                    "feature_flags": [],
                },
                "endpoints": [
                    {"name": "initialize"},
                    {"name": "set_paused"},
                    {"name": "liquidity"},
                    {"name": "deposit"},
                    {"name": "flash_loan"},
                ],
            },
        },
    }


class CrossContractDiscoveryAndFailClosedTest(unittest.TestCase):
    def test_per_crate_shim_names_and_collision_detection(self):
        a = cc.per_crate_shim_names("caller-vault", Path("/ws/caller-vault/Cargo.toml"))
        b = cc.per_crate_shim_names("callee-pool", Path("/ws/callee-pool/Cargo.toml"))
        self.assertNotEqual(a["sdk_shim"], b["sdk_shim"])
        self.assertNotEqual(a["oz_shim"], b["oz_shim"])
        self.assertNotEqual(a["crate_ns"], b["crate_ns"])
        cc._assert_no_shim_collisions([a, b])

        # Normalized `-` vs `_` identifier collision or duplicate Lean namespace fails closed.
        c1 = {"sdk_shim": "srbl_sdk_foo-bar", "oz_shim": "oz_1", "fpm_shim": "fpm_1", "crate_ns": "FooBar"}
        c2 = {"sdk_shim": "srbl_sdk_foo_bar", "oz_shim": "oz_2", "fpm_shim": "fpm_2", "crate_ns": "Other"}
        with self.assertRaisesRegex(CheckError, "collision"):
            cc._assert_no_shim_collisions([c1, c2])

        n1 = {"sdk_shim": "s1", "oz_shim": "o1", "fpm_shim": "f1", "crate_ns": "Vault"}
        n2 = {"sdk_shim": "s2", "oz_shim": "o2", "fpm_shim": "f2", "crate_ns": "Vault"}
        with self.assertRaisesRegex(CheckError, "colliding Lean namespace"):
            cc._assert_no_shim_collisions([n1, n2])

    def test_discover_workspace_graph_fixed_and_buggy_variants(self):
        with tempfile.TemporaryDirectory() as tmp:
            fixed_ws = _materialize_cross_vault(Path(tmp) / "fixed")
            graph = cc.discover_workspace_graph(_scan_report(fixed_ws), fixed_ws)
            self.assertEqual(graph["format"], cc.FORMAT)
            self.assertIn("PoolClient", graph["client_traits"])
            by_ep = {e["caller_ep"]: e for e in graph["edges"]}
            self.assertEqual(set(by_ep), {"invest", "flash_swap"})
            self.assertEqual(by_ep["invest"]["callee_kind"], "workspace_contract")
            self.assertEqual(by_ep["invest"]["callee_pkg"], "callee-pool")
            self.assertEqual(by_ep["invest"]["return_handling"], "checked_try")
            self.assertEqual(by_ep["flash_swap"]["callee_kind"], "workspace_contract")
            self.assertTrue(by_ep["flash_swap"]["target_validated"])

            try_ws = _materialize_cross_vault(Path(tmp) / "try_bug", feature="bug-unchecked-try")
            try_graph = cc.discover_workspace_graph(_scan_report(try_ws), try_ws)
            try_ep = next(e for e in try_graph["edges"] if e["caller_ep"] == "invest")
            self.assertEqual(try_ep["return_handling"], "unchecked_ignored_try")

            unval_ws = _materialize_cross_vault(Path(tmp) / "unval_bug", feature="bug-unvalidated-callee")
            unval_graph = cc.discover_workspace_graph(_scan_report(unval_ws), unval_ws)
            unval_ep = next(e for e in unval_graph["edges"] if e["caller_ep"] == "flash_swap")
            self.assertEqual(unval_ep["callee_kind"], "dynamic_unvalidated")
            self.assertFalse(unval_ep["target_validated"])

    def test_verify_edge_fails_closed_for_external_or_missing_elab(self):
        opaque_edge = {
            "id": "xcall:caller::ep:L10",
            "caller_pkg": "caller",
            "caller_ep": "ep",
            "callee_kind": "external_opaque_wasm",
            "callee_pkg": None,
            "callee_ep": "call",
        }
        res_ext = ccp.verify_edge(opaque_edge, None, None, REPO)
        self.assertEqual(res_ext["status"], "open_external_callee")
        self.assertFalse(res_ext["axioms_ok"])

        ws_edge = dict(opaque_edge, callee_kind="workspace_contract", callee_pkg="callee")
        res_missing = ccp.verify_edge(ws_edge, None, None, REPO)
        self.assertEqual(res_missing["status"], "open_unverified")
        self.assertFalse(res_missing["axioms_ok"])


@unittest.skipUnless(_tools_ready(), "requires cargo, charon, aeneas, lake, and primed CrossContract.olean")
class CrossContractExtractionAndProofTest(unittest.TestCase):
    def test_fixed_cross_vault_workspace_proves_composed_and_suite_verify_workspace(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            ws = _materialize_cross_vault(root / "ws")
            out = root / "suite_out"
            report = suite.verify_workspace(_scan_report(ws), ws, REPO, out, run_replay=False)
            self.assertEqual(report["format"], "srbl-workspace-cross-contract-v1")
            self.assertEqual(report["status"], "proved")
            self.assertEqual(report["counts"], {"edges": 2, "proved": 2, "refuted": 0, "open": 0})
            self.assertTrue((out / "cross_contract_report.json").is_file())
            self.assertTrue((out / "cross_contract_report.md").is_file())
            for edge_res in report["edges"]:
                self.assertEqual(edge_res["status"], "proved_composed")
                self.assertTrue(edge_res["axioms_ok"])

    def test_buggy_unchecked_try_and_unvalidated_callee_refute_in_lean_and_confirm_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)

            # 1. unchecked_ignored_try
            try_ws = _materialize_cross_vault(root / "try_ws", feature="bug-unchecked-try")
            try_graph = cc.discover_workspace_graph(_scan_report(try_ws), try_ws)
            try_edge = next(e for e in try_graph["edges"] if e["caller_ep"] == "invest")
            pair_try = cc.extract_workspace_pair("caller-vault", "callee-pool", try_ws, REPO, root / "pair_try")
            caller_elab = aeneas_module.elaborate_single(
                Path(pair_try["caller"]["module_dir"]), crate_ns=pair_try["caller"]["crate_ns"]
            )
            callee_elab = aeneas_module.elaborate_single(
                Path(pair_try["callee"]["module_dir"]), crate_ns=pair_try["callee"]["crate_ns"]
            )
            res_try = ccp.verify_edge(
                try_edge,
                caller_elab,
                callee_elab,
                REPO,
                out_dir=root / "edge_try",
                workspace=try_ws,
                run_replay=True,
            )
            self.assertEqual(res_try["status"], "refuted_unchecked_try")
            self.assertTrue(res_try["axioms_ok"])
            self.assertTrue(Path(res_try["refutation_lean"]).is_file())
            self.assertEqual(res_try["witness_replay"]["status"], "confirmed")

            # 2. dynamic_unvalidated callee
            unval_ws = _materialize_cross_vault(root / "unval_ws", feature="bug-unvalidated-callee")
            unval_graph = cc.discover_workspace_graph(_scan_report(unval_ws), unval_ws)
            unval_edge = next(e for e in unval_graph["edges"] if e["caller_ep"] == "flash_swap")
            pair_unval = cc.extract_workspace_pair(
                "caller-vault", "callee-pool", unval_ws, REPO, root / "pair_unval"
            )
            caller_elab2 = aeneas_module.elaborate_single(
                Path(pair_unval["caller"]["module_dir"]), crate_ns=pair_unval["caller"]["crate_ns"]
            )
            callee_elab2 = aeneas_module.elaborate_single(
                Path(pair_unval["callee"]["module_dir"]), crate_ns=pair_unval["callee"]["crate_ns"]
            )
            res_unval = ccp.verify_edge(
                unval_edge,
                caller_elab2,
                callee_elab2,
                REPO,
                out_dir=root / "edge_unval",
                workspace=unval_ws,
                run_replay=True,
            )
            self.assertEqual(res_unval["status"], "refuted_untrusted_callee")
            self.assertTrue(res_unval["axioms_ok"])
            self.assertTrue(Path(res_unval["refutation_lean"]).is_file())
            self.assertEqual(res_unval["witness_replay"]["status"], "confirmed")


if __name__ == "__main__":
    unittest.main()
