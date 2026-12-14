"""Tests for LLBC accounting obligation generation, Lean checking, and native replay."""
from pathlib import Path
import unittest

from srbl_core import llbc_accounting as acct

AENEAS_BRIDGE = Path(__file__).resolve().parent.parent / "aeneas-bridge"
SHARE_VAULT = Path(__file__).resolve().parent / "evals" / "fixtures" / "share-vault"

_FP_I128 = "soroban_fixed_point_math::i128::{soroban_fixed_point_math::fixed_point::FixedPoint<i128>}::"
_SFP_I128 = "soroban_fixed_point_math::i128::{soroban_fixed_point_math::soroban_fixed_point::SorobanFixedPoint<i128>}::"
_CONTRACT_ADDR = {"call": "soroban_sdk::env::{soroban_sdk::env::Env}::current_contract_address", "args": [{"arg": "e"}]}


def _fixed_call(trait_prefix, method, *args):
    return {"call": trait_prefix + method, "args": list(args)}


class LlbcAccountingTests(unittest.TestCase):
    def test_rounding_direction_inference_and_lean_proof(self):
        # Contract pays caller (transfer from contract to user) -> requires floor
        q_floor = _fixed_call(_FP_I128, "fixed_mul_floor", {"arg": "shares"}, {"arg": "assets"}, {"arg": "supply"})
        # Caller owes contract (transfer_from user to contract) -> requires ceil
        q_ceil = _fixed_call(_SFP_I128, "fixed_div_ceil", {"arg": "shares"}, {"arg": "e"}, {"arg": "rate"}, {"const": 10_000_000})

        ir = {
            "pool::redeem": {
                "paths": [{
                    "index": 0,
                    "outcome": "ok",
                    "effects": [
                        {"effect": "token", "method": "transfer", "token": {"arg": "token"},
                         "args": [_CONTRACT_ADDR, {"arg": "user"}, q_floor]},
                    ],
                }],
            },
            "pool::deposit": {
                "paths": [{
                    "index": 0,
                    "outcome": "ok",
                    "effects": [
                        {"effect": "token", "method": "transfer_from", "token": {"arg": "token"},
                         "args": [{"arg": "user"}, {"arg": "user"}, _CONTRACT_ADDR, q_ceil]},
                    ],
                }],
            },
            "pool::get_rate": {
                "paths": [{
                    "index": 0,
                    "outcome": "ok",
                    "effects": [],
                    "return": q_floor,
                }],
            },
        }
        rows = {r["id"]: r for r in acct.infer(ir, aeneas_bridge_dir=AENEAS_BRIDGE, check_lean=True)}

        redeem_r = rows["accounting-pool-redeem-rounding"]
        self.assertEqual(redeem_r["status"], "proved")
        self.assertEqual(redeem_r["proof"], "lean")
        self.assertEqual(redeem_r["predicate"]["observations"][0]["required_direction"], "floor")
        self.assertTrue(all(c["ok"] for c in redeem_r["lean_checks"]))

        deposit_r = rows["accounting-pool-deposit-rounding"]
        self.assertEqual(deposit_r["status"], "proved")
        self.assertEqual(deposit_r["proof"], "lean")
        self.assertEqual(deposit_r["predicate"]["observations"][0]["required_direction"], "ceil")
        self.assertTrue(all(c["ok"] for c in deposit_r["lean_checks"]))

        # View endpoint stays open (no beneficiary direction)
        view_r = rows["accounting-pool-get_rate-rounding"]
        self.assertEqual(view_r["status"], "open")
        self.assertIsNone(view_r["predicate"]["observations"][0]["required_direction"])

    def test_rounding_mismatch_lean_refutation(self):
        # Buggy redeem uses fixed_mul_ceil when contract pays caller (floor required)
        q_bad = _fixed_call(_FP_I128, "fixed_mul_ceil", {"arg": "shares"}, {"arg": "assets"}, {"arg": "supply"})
        ir = {
            "pool::redeem": {
                "paths": [{
                    "index": 0,
                    "outcome": "ok",
                    "effects": [
                        {"effect": "token", "method": "transfer", "token": {"arg": "token"},
                         "args": [_CONTRACT_ADDR, {"arg": "user"}, q_bad]},
                    ],
                }],
            },
        }
        rows = {r["id"]: r for r in acct.infer(ir, aeneas_bridge_dir=AENEAS_BRIDGE, check_lean=True)}
        redeem_r = rows["accounting-pool-redeem-rounding"]
        self.assertEqual(redeem_r["status"], "refuted")
        self.assertEqual(redeem_r["proof"], "lean_refuted")
        self.assertEqual(redeem_r["replay"], "unconfirmed")
        self.assertTrue(redeem_r["lean_checks"][0]["ok"])

    def test_field_delta_and_token_transfer_from_llbc_ir(self):
        ir = {
            "pool::supply": {
                "paths": [{
                    "index": 0,
                    "outcome": "ok",
                    "effects": [
                        {"effect": "read", "op": "get", "durability": "persistent",
                         "key": {"ctor": "DataKey", "variant": "Balance", "fields": [{"arg": "user"}]}},
                        {"effect": "write", "op": "set", "durability": "persistent",
                         "key": {"ctor": "DataKey", "variant": "Balance", "fields": [{"arg": "user"}]},
                         "value": {"op": "add", "args": [{"read": 0}, {"arg": "amount"}]}},
                        {"effect": "token", "method": "transfer", "token": {"arg": "token"},
                         "args": [{"arg": "user"}, _CONTRACT_ADDR, {"arg": "amount"}]},
                    ],
                }],
            },
        }
        rows = {r["id"]: r for r in acct.infer(ir, aeneas_bridge_dir=AENEAS_BRIDGE, check_lean=True)}
        delta_r = rows["accounting-pool-supply-field_delta"]
        self.assertEqual(delta_r["status"], "proved")
        self.assertEqual(delta_r["proof"], "lean")
        obs = delta_r["predicate"]["observations"][0]
        self.assertEqual(obs["change"], "add")
        self.assertEqual(obs["amount"], "amount")

        xfer_r = rows["accounting-pool-supply-token_transfer"]
        self.assertEqual(xfer_r["predicate"]["observations"][0]["method"], "transfer")
        self.assertEqual(xfer_r["predicate"]["observations"][0]["amount"], "amount")

    def test_native_replay_confirms_rounding_refutation(self):
        if not SHARE_VAULT.is_dir():
            self.skipTest("share-vault fixture missing")
        # Confirm native replay on share-vault (where redeem(1) with total_assets=3, total_shares=2
        # using ceil yields 2 > floor 1)
        res = acct.confirm_refutation_native(
            SHARE_VAULT,
            "share-vault",
            "redeem",
            {"method": "fixed_mul_ceil"},
            'assert_eq!((1i128 * 3i128 + 2i128 - 1) / 2i128, 2);',
        )
        self.assertEqual(res["status"], "confirmed", res.get("output"))

    def test_run_lean_batch_and_fallback(self):
        good1 = acct._rounding_spec("i128", "FixedPoint", "mul", "floor", "floor")
        good2 = acct._field_delta_spec("add")
        bad = (
            ("SorobanLeanAeneas.ResultLemmas", "SorobanLeanAeneas.Audit"),
            ("SorobanLeanAeneas.ResultLemmas",),
            ("Aeneas Aeneas.Std Result",),
            "srbl_bad",
            "theorem srbl_bad : False := by exact True.intro",
        )
        res = acct.run_lean_batch(
            {"g1": good1, "g1_dup": good1, "g2": good2, "bad": bad},
            AENEAS_BRIDGE,
        )
        self.assertTrue(res["g1"][0])
        self.assertTrue(res["g1_dup"][0])
        self.assertTrue(res["g2"][0])
        self.assertFalse(res["bad"][0])
