"""Tests for uniform endpoint signature argument validation (`arg_validation.py`)."""

from pathlib import Path
import shutil
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import aeneas_module, arg_validation as av, funs_claims, witness_replay
from srbl_core.execution import CheckError

REPO = Path(__file__).resolve().parents[2]
ARG_GUARD_FIXTURE = REPO / "cli/evals/fixtures/arg-guard-vault"
ARG_GUARD_LOCK = REPO / "cli/evals/fixtures/locks/arg-guard-vault.lock"


def _ep(
    name: str,
    inputs: list[tuple[str, object]],
    *,
    checks: dict[str, list[dict]] | None = None,
    uses: dict[str, list[dict]] | None = None,
    storages: list[dict] | None = None,
    external_calls: list[dict] | None = None,
    authorizations: list[dict] | None = None,
    asserts_panics: list[dict] | None = None,
):
    param_flow = {}
    for pname, _ in inputs:
        param_flow[pname] = {
            "checks": (checks or {}).get(pname, []),
            "uses": (uses or {}).get(pname, []),
        }
    ep_rec = {
        "endpoint": f"vault::{name}",
        "root": {"llbc_path": f"vault::{name}"},
        "abi_inputs": [{"name": n, "type": t} for n, t in inputs],
        "params": ["env", *[n for n, _ in inputs]],
        "param_flow": param_flow,
        "storages": storages or [],
        "external_calls": external_calls or [],
        "authorizations": authorizations or [],
        "asserts_panics": asserts_panics or [],
        "paths": [],
    }
    return ep_rec


class ArgValidationClassificationTest(unittest.TestCase):
    def test_detects_all_unvalidated_parameter_classes_and_fails_closed(self):
        cases = [
            (
                "unvalidated_negative_or_zero_signed_amount",
                _ep(
                    "withdraw",
                    [("amount", "i128")],
                    uses={"amount": [{"kind": "storage_set", "pc": 20}]},
                    storages=[{"op": "set", "pc": 20, "key": "Balances"}],
                ),
            ),
            (
                "zero_divisor_or_denominator",
                _ep(
                    "scale_div",
                    [("denom", "i128")],
                    uses={"denom": [{"kind": "div", "pc": 18}]},
                ),
            ),
            (
                "unbounded_bps_fee_slippage_window",
                _ep(
                    "set_fee",
                    [("fee_bps", "u32")],
                    uses={"fee_bps": [{"kind": "storage_set", "pc": 15}]},
                    storages=[{"op": "set", "pc": 15, "key": "FeeBps"}],
                ),
            ),
            (
                "unchecked_lossy_cast_or_overflow",
                _ep(
                    "set_rate",
                    [("rate", "i128")],
                    uses={"rate": [{"kind": "cast", "pc": 14}]},
                ),
            ),
            (
                "self_or_zero_or_unauthed_address",
                _ep(
                    "transfer_admin",
                    [("admin", "address")],
                    uses={"admin": [{"kind": "storage_set", "pc": 12}]},
                ),
            ),
            (
                "empty_or_unbounded_collection",
                _ep("batch_credit", [("items", {"vec": {"element_type": "i128"}})]),
            ),
            (
                "invalid_enum_or_struct_invariant",
                _ep(
                    "apply_cfg",
                    [("cfg", {"udt": {"name": "PoolConfig"}})],
                    uses={"cfg": [{"kind": "storage_set", "pc": 25}]},
                ),
            ),
            (
                "late_validation_after_effect",
                _ep(
                    "late_withdraw",
                    [("amount", "i128")],
                    checks={"amount": [{"kind": "gt_zero", "pc": 30}]},
                    uses={"amount": [{"kind": "storage_set", "pc": 10}]},
                    storages=[{"op": "set", "pc": 10, "key": "Balances"}],
                ),
            ),
        ]
        for expected_cls, ep_rec in cases:
            with self.subTest(finding_class=expected_cls):
                res = av.audit_endpoint(ep_rec, check_lean=False)
                classes = {f["finding_class"] for f in res["findings"]}
                self.assertIn(expected_cls, classes)
                row = next(f for f in res["findings"] if f["finding_class"] == expected_cls)
                self.assertEqual(row["format"], av.FORMAT)
                # Without Lean elaboration/proof, status must fail closed.
                self.assertEqual(row["status"], "open_unverified")
                if expected_cls == "late_validation_after_effect":
                    self.assertEqual(row["guard_order"], "post_effect_late")

    def test_guard_execution_order_pre_auth_vs_post_auth_pre_effect(self):
        ep_pre = _ep(
            "deposit_pre",
            [("owner", "address"), ("amount", "i128")],
            checks={"amount": [{"kind": "gt_zero", "pc": 5}]},
            uses={"amount": [{"kind": "storage_set", "pc": 25}]},
            storages=[{"op": "set", "pc": 25, "key": "Balances"}],
            authorizations=[{"pc": 10, "target": "owner", "args": ["owner"]}],
        )
        ep_post = _ep(
            "deposit_post",
            [("owner", "address"), ("amount", "i128")],
            checks={"amount": [{"kind": "gt_zero", "pc": 15}]},
            uses={"amount": [{"kind": "storage_set", "pc": 25}]},
            storages=[{"op": "set", "pc": 25, "key": "Balances"}],
            authorizations=[{"pc": 10, "target": "owner", "args": ["owner"]}],
        )
        pre_row = next(
            f for f in av.audit_endpoint(ep_pre, check_lean=False)["findings"] if f["parameter"] == "amount"
        )
        post_row = next(
            f for f in av.audit_endpoint(ep_post, check_lean=False)["findings"] if f["parameter"] == "amount"
        )
        self.assertEqual(pre_row["finding_class"], "guarded_pre_effect")
        self.assertEqual(pre_row["guard_order"], "pre_auth")
        self.assertEqual(post_row["finding_class"], "guarded_pre_effect")
        self.assertEqual(post_row["guard_order"], "post_auth_pre_effect")

    def test_audit_package_filters_by_package_name(self):
        ir = {
            "endpoints": {
                "pkg_a::withdraw": _ep(
                    "withdraw",
                    [("amount", "i128")],
                    uses={"amount": [{"kind": "storage_set", "pc": 12}]},
                ),
                "pkg_b::set_fee": _ep(
                    "set_fee",
                    [("fee_bps", "u32")],
                    uses={"fee_bps": [{"kind": "storage_set", "pc": 12}]},
                ),
            }
        }
        a_rows = av.audit_package("pkg_a", ir, check_lean=False)
        self.assertTrue(a_rows)
        self.assertTrue(all(r["entrypoints"][0].startswith("pkg_a::") for r in a_rows))


class ArgValidationLeanAndReplayTest(unittest.TestCase):
    @unittest.skipUnless(
        (REPO / "aeneas-bridge/.lake/build/lib/lean/SorobanLeanAeneas/DraftBridge.olean").is_file()
        and (REPO / ".lake/build/lib/lean/SorobanLean/ProofAudit.olean").is_file()
        and shutil.which("lake") is not None,
        "requires primed Lean + DraftBridge.olean",
    )
    def test_lean_binding_against_funs_index_and_elaborated_module(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            mod_dir = root / "EndpointScan"
            mod_dir.mkdir(parents=True)
            (mod_dir / "TypesExternal_Template.lean").write_text("axiom ExtEnv : Type\n")
            (mod_dir / "Types.lean").write_text("namespace vault\nend vault\n")
            (mod_dir / "FunsExternal_Template.lean").write_text(
                "open Aeneas\naxiom host_write (e : ExtEnv) : Result Unit\n"
            )
            (mod_dir / "Funs.lean").write_text(
                "namespace vault\n"
                "/-- [vault::set_fee] -/\n"
                "def set_fee (e : ExtEnv) (fee_bps : Std.U32) : Result Unit :=\n"
                "  if fee_bps ≤ 1000#u32 then host_write e else fail .panic\n"
                "end vault\n"
            )
            elab = aeneas_module.elaborate_single(mod_dir, crate_ns="vault")
            index = funs_claims.FunsIndex.from_dir(mod_dir)
            ep_rec = _ep(
                "set_fee",
                [("fee_bps", "u32")],
                checks={"fee_bps": [{"kind": "upper_bound", "pc": 4}]},
                uses={"fee_bps": [{"kind": "storage_set", "pc": 12}]},
                storages=[{"op": "set", "pc": 12, "key": "FeeBps"}],
            )
            res = av.audit_endpoint(
                ep_rec,
                funs_index=index,
                elab=elab,
                library=REPO,
                out_dir=root / "out",
                check_lean=True,
                replay_refutations=False,
            )
            row = res["findings"][0]
            self.assertEqual(row["status"], "proved_guarded")
            self.assertTrue(row["lean_theorem"]["axioms_ok"])

    def test_refutation_requires_confirmed_replay_to_upgrade_status(self):
        ep_rec = _ep(
            "withdraw",
            [("amount", "i128")],
            uses={"amount": [{"kind": "storage_set", "pc": 20}]},
            storages=[{"op": "set", "pc": 20, "key": "Balances"}],
        )
        scan = {
            "packages": {
                "vault": {
                    "endpoints": [
                        {
                            "name": "withdraw",
                            "abi": {"name": "withdraw", "inputs": [{"name": "amount", "type": "i128"}], "outputs": []},
                        }
                    ]
                }
            }
        }
        lean_ok = ({"name": "t", "statement": "s", "statement_sha256": "a" * 64, "axioms_ok": True, "axioms": []}, "refuted_lean_only")
        with tempfile.TemporaryDirectory() as tmp, \
                patch.object(av, "_lean_verify_param", return_value=lean_ok), \
                patch.object(witness_replay, "replay_call", return_value={"status": "confirmed", "observed": {"ok": True}}):
            res = av.audit_endpoint(
                ep_rec, scan=scan, package="vault", cache=Path(tmp), check_lean=True, replay_refutations=True
            )
        self.assertEqual(res["findings"][0]["status"], "refuted_confirmed")
        self.assertEqual(res["findings"][0]["witness_replay"]["status"], "confirmed")

        with tempfile.TemporaryDirectory() as tmp, \
                patch.object(av, "_lean_verify_param", return_value=lean_ok), \
                patch.object(witness_replay, "replay_call", return_value={"status": "not_reached", "reason": "aborted"}):
            res2 = av.audit_endpoint(
                ep_rec, scan=scan, package="vault", cache=Path(tmp), check_lean=True, replay_refutations=True
            )
        self.assertEqual(res2["findings"][0]["status"], "refuted_lean_only")
        self.assertEqual(res2["findings"][0]["witness_replay"]["status"], "not_reached")

    @unittest.skipUnless(
        ARG_GUARD_FIXTURE.is_dir() and ARG_GUARD_LOCK.is_file() and shutil.which("cargo") is not None,
        "requires arg-guard-vault fixture, lockfile, and cargo",
    )
    def test_native_replay_confirms_arg_guard_vault_unbounded_fee_bug(self):
        with tempfile.TemporaryDirectory() as tmp:
            ws = Path(tmp) / "ws"
            shutil.copytree(ARG_GUARD_FIXTURE, ws)
            shutil.copyfile(ARG_GUARD_LOCK, ws / "Cargo.lock")
            lib_rs = ws / "src/lib.rs"
            # Apply the buggy twin patch (missing MAX_FEE_BPS check in set_fee).
            text = lib_rs.read_text()
            old = (
                '        #[cfg(not(feature = "bug-unbounded-fee"))]\n'
                "        assert!(fee_bps <= MAX_FEE_BPS);\n"
                '        #[cfg(feature = "bug-unbounded-fee")]\n'
                "        let _ = fee_bps;\n"
            )
            self.assertIn(old, text)
            lib_rs.write_text(text.replace(old, "        let _ = fee_bps;\n", 1))

            init_abi = {
                "name": "initialize",
                "inputs": [
                    {"name": "admin", "type": "address"},
                    {"name": "token_a", "type": "address"},
                    {"name": "token_b", "type": "address"},
                ],
                "outputs": [],
            }
            abi = {
                "name": "set_fee",
                "inputs": [{"name": "fee_bps", "type": "u32"}],
                "outputs": [],
            }
            scan = {
                "workspace": str(ws),
                "packages": {
                    "arg-guard-vault": {
                        "project": {"source": "src/lib.rs", "manifest": "Cargo.toml"},
                        "endpoints": [
                            {"name": "initialize", "abi": init_abi},
                            {"name": "set_fee", "abi": abi},
                        ],
                    }
                },
            }
            setup = {
                "accounts": ["admin", "token_a", "token_b"],
                "tokens": [],
                "calls": [
                    {
                        "endpoint": "initialize",
                        "args": [
                            {"account": "admin"},
                            {"account": "token_a"},
                            {"account": "token_b"},
                        ],
                    }
                ],
            }
            try:
                res = witness_replay.replay_call(
                    scan,
                    "arg-guard-vault",
                    abi,
                    {"fee_bps": 20_000},
                    cache=Path(tmp) / "cache",
                    setup=setup,
                    expect_ok=True,
                )
            except CheckError as err:
                self.fail(f"native replay_call raised unexpected CheckError: {err}")
            self.assertEqual(res["status"], "confirmed")


class ArgValidationEdgeCasesTest(unittest.TestCase):
    def test_unavailable_endpoint_fails_closed(self):
        ep_rec = {
            "endpoint": "vault::broken",
            "status": "unavailable",
            "root": {"llbc_path": "vault::broken"},
            "abi_inputs": [{"name": "amount", "type": "i128"}],
            "params": ["env", "amount"],
        }
        res = av.audit_endpoint(ep_rec, check_lean=False, replay_refutations=False)
        self.assertEqual(res["findings"][0]["status"], "open_unverified")

    def test_mixed_pre_and_post_effect_checks_not_masked_by_min_pc(self):
        # An early check at pc=1 plus a post-effect check at pc=20 after a storage write at pc=10
        # must NOT falsely count as guarded_pre_effect via min(check_pcs).
        ep_rec = _ep(
            "deposit",
            [("amount", "i128")],
            checks={"amount": [
                {"kind": "branch_guard", "pc": 1},
                {"kind": "assert", "pc": 20},
            ]},
            storages=[{"effect": "write", "pc": 10, "key": {"const": "Bal"}, "value": {"arg": "amount"}}],
        )
        ep_rec["paths"] = [
            {"index": 0, "outcome": "ok", "effects": [{"effect": "write", "pc": 10}]},
            {"index": 1, "outcome": "ok", "effects": [{"effect": "write", "pc": 10}]},
        ]
        res = av.audit_endpoint(ep_rec, check_lean=False, replay_refutations=False)
        f = res["findings"][0]
        self.assertNotEqual(f["status"], "proved_guarded")

    def test_checked_op_in_asserts_panics_not_credited_as_branch_guard(self):
        ep_rec = _ep(
            "withdraw",
            [("amount", "i128")],
            checks={},
            storages=[{"effect": "write", "pc": 10, "key": {"const": "Bal"}, "value": {"arg": "amount"}}],
            asserts_panics=[{"kind": "checked_op", "pc": 2, "term": {"arg": "amount"}}],
        )
        res = av.audit_endpoint(ep_rec, check_lean=False, replay_refutations=False)
        f = res["findings"][0]
        self.assertEqual(f["finding_class"], "unvalidated_negative_or_zero_signed_amount")

    def test_ir_key_field_name_collision_not_credited_via_repr(self):
        # Parameter named "term" or "admin" must not pick up checks on another param just because
        # "term" or "admin" appears as a dict key/field name inside the other param's check IR.
        ep_rec = _ep(
            "configure",
            [("term", "i128"), ("other", "u32")],
            checks={"other": [{"kind": "assert", "pc": 2, "term": {"op": "le", "args": [{"arg": "other"}, {"const": 100}]}}]},
            storages=[{"effect": "write", "pc": 10, "key": {"const": "Cfg"}, "value": {"arg": "term"}}],
        )
        res = av.audit_endpoint(ep_rec, check_lean=False, replay_refutations=False)
        by_param = {f["parameter"]: f for f in res["findings"]}
        self.assertIn("term", by_param)
        self.assertEqual(by_param["term"]["finding_class"], "unvalidated_negative_or_zero_signed_amount")

    def test_unsigned_u128_amount_checks_trigger(self):
        ep_rec = _ep(
            "stake",
            [("amount", "u128")],
            checks={},
            storages=[{"effect": "write", "pc": 10, "key": {"const": "Stake"}, "value": {"arg": "amount"}}],
        )
        res = av.audit_endpoint(ep_rec, check_lean=False, replay_refutations=False)
        self.assertEqual(res["findings"][0]["finding_class"], "unvalidated_nonpositive_amount")


if __name__ == "__main__":
    unittest.main()
