"""Tests for LLBC accounting obligation generation, Lean checking, and native replay."""
from pathlib import Path
import unittest

from srbl_core import llbc_accounting as acct

AENEAS_BRIDGE = Path(__file__).resolve().parents[2] / "aeneas-bridge"
SHARE_VAULT = Path(__file__).resolve().parents[1] / "evals" / "fixtures" / "share-vault"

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
        self.assertEqual(redeem_r["status"], "open")
        self.assertEqual(redeem_r["proof"], "open")
        self.assertEqual(redeem_r["replay"], "replay_unconfirmed")
        self.assertTrue(redeem_r["lean_checks"][0]["ok"])

        import tempfile
        from unittest.mock import patch
        from srbl_core import witness_replay
        scan = {"packages": {"pool": {"endpoints": [
            {"name": "redeem", "abi": {"name": "redeem", "inputs": [
                {"name": "shares", "type": "i128"},
                {"name": "assets", "type": "i128"},
                {"name": "supply", "type": "i128"},
            ], "outputs": []}},
        ]}}}
        with tempfile.TemporaryDirectory() as td, \
                patch.object(witness_replay, "replay_call", return_value={"status": "confirmed"}):
            c_rows = {r["id"]: r for r in acct.infer(ir, aeneas_bridge_dir=AENEAS_BRIDGE, check_lean=True, scan=scan, out_dir=Path(td))}
        c_r = c_rows["accounting-pool-redeem-rounding"]
        self.assertEqual(c_r["status"], "refuted")
        self.assertEqual(c_r["proof"], "lean_refuted")
        self.assertEqual(c_r["replay"], "confirmed")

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

    def test_impl_callee_and_llbc_fallback(self):
        # 1. {impl} callee matching infers FixedPoint (3 args) vs SorobanFixedPoint (4 args)
        p3 = acct._parse_fixed_call({
            "call": "soroban_fixed_point_math::i128::{impl}::fixed_mul_floor",
            "args": [{"arg": "a"}, {"arg": "b"}, {"arg": "d"}],
        })
        self.assertEqual(p3["trait_kind"], "FixedPoint")
        p4 = acct._parse_fixed_call({
            "call": "soroban_fixed_point_math::i128::{impl}::fixed_div_floor",
            "args": [{"arg": "a"}, {"arg": "env"}, {"arg": "b"}, {"arg": "d"}],
        })
        self.assertEqual(p4["trait_kind"], "SorobanFixedPoint")

        # 2. When paths=[] (too_many_paths), infer(..., scan=...) falls back to contract.llbc
        import hashlib
        import json
        import tempfile
        from pathlib import Path

        def _op_local(idx):
            return {"Move": {"kind": {"Local": idx}, "ty": {"Deduplicated": 0}}}

        def _call_stmt(fid, args):
            return {"kind": {"Call": {
                "call": {"func": {"Regular": {"kind": {"Fun": fid}}}, "args": args},
                "dest": {"kind": {"Local": 0}},
            }}}

        llbc = {
            "translated": {
                "files": [],
                "item_names": {
                    "0": "pool::deposit",
                    "1": "soroban_fixed_point_math::i128::{impl}::fixed_mul_floor",
                    "2": "sep_41_token::{sep_41_token::TokenClient}::transfer",
                    "3": "pool::storage::set_balance",
                },
                "fun_decls": [
                    {
                        "def_id": 0,
                        "item_meta": {"name": [{"Ident": ["pool", {}]}, {"Ident": ["deposit", {}]}], "span": {}, "is_local": True},
                        "body": {"Structured": {
                            "locals": [{"name": "ret"}, {"name": "env"}, {"name": "user"}, {"name": "amt"}, {"name": "tok"}],
                            "body": {"statements": [
                                _call_stmt(1, [_op_local(3), _op_local(3), _op_local(3)]),
                                _call_stmt(2, [_op_local(4), _op_local(2), _op_local(1), _op_local(3)]),
                                _call_stmt(3, [_op_local(1), _op_local(2)]),
                                {"kind": {"Assign": [{"kind": {"Local": 0}}, {"BinaryOp": ["Add", _op_local(3), _op_local(3)]}]}},
                            ]},
                        }},
                    },
                    {"def_id": 1, "item_meta": {"name": [{"Ident": ["soroban_fixed_point_math", {}]}, {"Ident": ["i128", {}]}, {"Ident": ["{impl}", {}]}, {"Ident": ["fixed_mul_floor", {}]}], "span": {}, "is_local": False}, "body": None},
                    {"def_id": 2, "item_meta": {"name": [{"Ident": ["sep_41_token", {}]}, {"Ident": ["{sep_41_token::TokenClient}", {}]}, {"Ident": ["transfer", {}]}], "span": {}, "is_local": False}, "body": None},
                    {"def_id": 3, "item_meta": {"name": [{"Ident": ["pool", {}]}, {"Ident": ["storage", {}]}, {"Ident": ["set_balance", {}]}], "span": {}, "is_local": True}, "body": None},
                ],
                "trait_impls": [],
                "type_decls": [],
                "global_decls": [],
            }
        }
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            (root / "native").mkdir()
            llbc_path = root / "native" / "contract.llbc"
            raw = json.dumps(llbc).encode()
            llbc_path.write_bytes(raw)
            wasm_path = root / "contract.wasm"
            wasm_path.write_bytes(b"")
            scan = {"packages": {"pool": {
                "wasm": {"path": str(wasm_path)},
                "attempts": [{
                    "mode": "native",
                    "flags": {"charon": ["--dest-file", str(llbc_path)]},
                    "stages": [{"stage": "charon", "status": "passed"}],
                    "artifacts": {"contract.llbc": hashlib.sha256(raw).hexdigest()},
                }],
            }}}
            ir = {"pool::deposit": {"root": {"def_id": 0}, "status": "too_many_paths", "paths": []}}
            rows = {r["id"]: r for r in acct.infer(ir, aeneas_bridge_dir=AENEAS_BRIDGE, check_lean=True, scan=scan)}
            self.assertEqual(rows["accounting-pool-deposit-rounding"]["status"], "proved")
            self.assertEqual(rows["accounting-pool-deposit-rounding"]["proof"], "lean")
            self.assertEqual(rows["accounting-pool-deposit-field_delta"]["status"], "proved")
            self.assertEqual(rows["accounting-pool-deposit-token_transfer"]["predicate"]["observations"][0]["method"], "transfer")

    def test_aeneas_bridge_dir_resolution(self):
        import tempfile
        from pathlib import Path
        from srbl_core import repository

        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            bridge = root / "aeneas-bridge"
            bridge.mkdir()
            (bridge / "SorobanLeanAeneas.lean").write_text("-- stub\n")
            sub = root / "SorobanLean"
            sub.mkdir()
            self.assertEqual(repository._aeneas_bridge_dir(root), bridge.resolve())
            self.assertEqual(repository._aeneas_bridge_dir(sub), bridge.resolve())
            self.assertIsNone(repository._aeneas_bridge_dir(root / "missing" / "nested"))

    def test_nested_fixed_point_div_not_flagged_as_div_before_mul(self):
        nested_div = _fixed_call(_FP_I128, "fixed_div_floor", {"arg": "amount"}, {"arg": "scale"}, {"const": 1})
        scaled_mul = _fixed_call(_FP_I128, "fixed_mul_floor", nested_div, {"arg": "price"}, {"const": 1})
        inline_mul = {"op": "mul", "args": [nested_div, {"arg": "price"}]}
        ir = {
            "pool::quote": {
                "paths": [{
                    "index": 0,
                    "outcome": "ok",
                    "effects": [],
                    "return": {"op": "add", "args": [scaled_mul, inline_mul]},
                }],
            },
        }
        rows = {r["id"]: r for r in acct.infer(ir, aeneas_bridge_dir=AENEAS_BRIDGE, check_lean=True)}
        self.assertNotIn("accounting-pool-quote-div_before_mul", rows)

    def test_raw_div_theorem_spec_generation(self):
        spec_signed_floor = acct._rounding_spec("i128", "RawDiv", "div", "truncate", "floor")
        self.assertIsNotNone(spec_signed_floor)
        self.assertEqual(spec_signed_floor[3], "srbl_raw_div_floor_refutation")
        self.assertIn("IScalar.div", spec_signed_floor[4])

        spec_unsigned_floor = acct._rounding_spec("u128", "RawDiv", "div", "truncate", "floor")
        self.assertIsNotNone(spec_unsigned_floor)
        self.assertEqual(spec_unsigned_floor[3], "srbl_raw_div_spec")
        self.assertIn("UScalar.div", spec_unsigned_floor[4])

        spec_ceil = acct._rounding_spec("u64", "RawDiv", "div", "truncate", "ceil")
        self.assertIsNotNone(spec_ceil)
        self.assertEqual(spec_ceil[3], "srbl_raw_div_ceil_refutation")
        self.assertIn("UScalar.div", spec_ceil[4])

    def test_mixed_floor_ceil_suppressed_without_replay(self):
        q_floor = _fixed_call(_FP_I128, "fixed_mul_floor", {"arg": "shares"}, {"arg": "assets"}, {"arg": "supply"})
        q_ceil = _fixed_call(_FP_I128, "fixed_mul_ceil", {"arg": "fee"}, {"arg": "assets"}, {"arg": "supply"})
        # Heuristic-only (non-sink-proven) mixed floor/ceil suppresses required_direction and verifies actual ops.
        ir = {
            "pool::redeem": {
                "paths": [{
                    "index": 0,
                    "outcome": "ok",
                    "effects": [],
                    "return": {"op": "add", "args": [q_floor, q_ceil]},
                }],
            },
        }
        rows = {r["id"]: r for r in acct.infer(ir, aeneas_bridge_dir=AENEAS_BRIDGE, check_lean=True)}
        r = rows["accounting-pool-redeem-rounding"]
        self.assertEqual(r["status"], "proved")
        self.assertTrue(r["lean_checks"] and all(c["ok"] for c in r["lean_checks"]))
        for obs in r["predicate"]["observations"]:
            self.assertIsNone(obs["required_direction"])
            self.assertIn("mixed floor/ceil", obs.get("rationale", ""))

    def test_raw_div_ceil_refutation_compiles_all_widths_without_tmp_leaks(self):
        before_tmps = set(AENEAS_BRIDGE.glob("tmp*.lean"))
        specs = {}
        for ty in ("i32", "u32", "i64", "u64", "i128", "u128"):
            spec = acct._rounding_spec(ty, "RawDiv", "div", "truncate", "ceil")
            self.assertIsNotNone(spec, ty)
            specs[("raw_ceil", ty)] = spec
        results = acct.run_lean_batch(specs, AENEAS_BRIDGE)
        after_tmps = set(AENEAS_BRIDGE.glob("tmp*.lean"))
        self.assertEqual(after_tmps - before_tmps, set())
        for ty in ("i32", "u32", "i64", "u64", "i128", "u128"):
            ok, axioms, diag = results[("raw_ceil", ty)]
            self.assertTrue(ok, f"{ty} RawDiv ceil refutation failed: {diag}")
            self.assertTrue(set(axioms) <= {"propext", "Quot.sound", "Classical.choice"}, (ty, axioms))

    def test_raw_div_u64_floor_proves_cleanly(self):
        raw_div = {"op": "div", "ty": "u64", "args": [{"arg": "shares"}, {"arg": "supply"}]}
        ir = {
            "pool::redeem": {
                "paths": [{
                    "index": 0,
                    "outcome": "ok",
                    "effects": [
                        {"effect": "token", "method": "transfer", "token": {"arg": "token"},
                         "args": [_CONTRACT_ADDR, {"arg": "user"}, raw_div]},
                    ],
                }],
            },
        }
        rows = {r["id"]: r for r in acct.infer(ir, aeneas_bridge_dir=AENEAS_BRIDGE, check_lean=True)}
        r = rows["accounting-pool-redeem-rounding"]
        self.assertEqual(r["status"], "proved")
        self.assertEqual(r["proof"], "lean")
        self.assertTrue(r["lean_checks"] and all(c["ok"] for c in r["lean_checks"]))

    def test_two_arg_div_floor_and_checked_mul_detected_as_div_before_mul(self):
        two_arg_div = {
            "call": "soroban_fixed_point_math::i128::div_floor",
            "args": [{"arg": "amount"}, {"arg": "scale"}],
        }
        expr1 = {"op": "mul", "args": [two_arg_div, {"arg": "price"}]}
        expr2 = {
            "call": "core::num::impl::checked_mul",
            "args": [{"op": "div", "args": [{"arg": "amount"}, {"arg": "scale"}]}, {"arg": "price"}],
        }
        for idx, expr in enumerate((expr1, expr2)):
            ir = {
                f"pool::calc_{idx}": {
                    "paths": [{"index": 0, "outcome": "ok", "effects": [], "return": expr}],
                }
            }
            rows = {r["id"]: r for r in acct.infer(ir, aeneas_bridge_dir=AENEAS_BRIDGE, check_lean=True)}
            row = rows[f"accounting-pool-calc_{idx}-div_before_mul"]
            self.assertEqual(row["status"], "open", (idx, row))
            self.assertEqual(row["proof"], "open")
            self.assertEqual(row["replay"], "replay_unconfirmed")
            self.assertTrue(row["lean_checks"] and all(c["ok"] for c in row["lean_checks"]))
            self.assertEqual(row["predicate"]["operation"], "div_before_mul")

        import tempfile
        from unittest.mock import patch
        from srbl_core import witness_replay
        scan = {"packages": {"pool": {"endpoints": [
            {"name": "calc_0", "abi": {"name": "calc_0", "inputs": [
                {"name": "amount", "type": "i128"},
                {"name": "price", "type": "i128"},
                {"name": "scale", "type": "i128"},
            ], "outputs": []}},
        ]}}}
        ir_one = {"pool::calc_0": {"paths": [{"index": 0, "outcome": "ok", "effects": [], "return": expr1}]}}
        with tempfile.TemporaryDirectory() as td, \
                patch.object(witness_replay, "replay_call", return_value={"status": "confirmed"}):
            c_rows = {r["id"]: r for r in acct.infer(ir_one, aeneas_bridge_dir=AENEAS_BRIDGE, check_lean=True, scan=scan, out_dir=Path(td))}
        c_row = c_rows["accounting-pool-calc_0-div_before_mul"]
        self.assertEqual(c_row["status"], "refuted")
        self.assertEqual(c_row["proof"], "lean_refuted")
        self.assertEqual(c_row["replay"], "confirmed")

    def test_failed_funs_binding_fails_closed_all_accounting_builders(self):
        bad_fb = {"status": "open", "axioms_ok": False}
        good_fb = {"status": "bound", "axioms_ok": True}

        r_site = [{
            "method": "fixed_mul_floor", "direction": "floor", "required_direction": "floor",
            "scalar_ty": "i128", "trait_kind": "FixedPoint", "op_kind": "mul",
        }]
        r_batch = {("rounding", "pool::ep", 0): (True, ["propext"], None)}
        r_bad = acct._build_rounding_row("pool::ep", r_site, r_batch, funs_binding=bad_fb)
        r_good = acct._build_rounding_row("pool::ep", r_site, r_batch, funs_binding=good_fb)
        self.assertEqual((r_bad["status"], r_bad["proof"]), ("open", "open"))
        self.assertEqual((r_good["status"], r_good["proof"]), ("proved", "lean"))

        dbm_site = [{
            "kind": "mul_before_div", "method": "i256_mul_then_div",
            "direction": "mul_before_div", "required_direction": "mul_before_div", "expr": "x",
        }]
        dbm_batch = {("dbm", "pool::ep", 0): (True, ["propext"], None)}
        d_bad = acct._build_div_before_mul_row("pool::ep", dbm_site, dbm_batch, funs_binding=bad_fb)
        d_good = acct._build_div_before_mul_row("pool::ep", dbm_site, dbm_batch, funs_binding=good_fb)
        self.assertEqual((d_bad["status"], d_bad["proof"]), ("open", "open"))
        self.assertEqual((d_good["status"], d_good["proof"]), ("proved", "lean"))

        delta_site = [{"field": "Bal", "change": "add", "amount": "x", "lhs": "y", "path_index": 0}]
        delta_batch = {("delta", "pool::ep", "add"): (True, ["propext"], None)}
        fd_bad = acct._build_delta_row("pool::ep", delta_site, delta_batch, funs_binding=bad_fb)
        fd_good = acct._build_delta_row("pool::ep", delta_site, delta_batch, funs_binding=good_fb)
        self.assertEqual((fd_bad["status"], fd_bad["proof"]), ("open", "open"))
        self.assertEqual((fd_good["status"], fd_good["proof"]), ("proved", "lean"))

    def test_const_val_inline_ceil_parse_fixed_call(self):
        one = {"const": 1, "ty": "i128"}
        cast_one = {"op": "cast", "args": [{"const": "1i128"}]}
        self.assertEqual(acct._const_val(one), 1)
        self.assertEqual(acct._const_val(cast_one), 1)

        x = {"arg": "shares"}
        d = {"arg": "total_shares"}
        # Form 1: ((x + d) - 1) / d
        expr1 = {"op": "div", "ty": "i128", "args": [{"op": "sub", "args": [{"op": "add", "args": [x, d]}, one]}, d]}
        # Form 2: (x + (d - 1)) / d
        expr2 = {"op": "div", "ty": "i128", "args": [{"op": "add", "args": [x, {"op": "sub", "args": [d, one]}]}, d]}
        for expr in (expr1, expr2):
            parsed = acct._parse_fixed_call(expr)
            self.assertIsNotNone(parsed, expr)
            self.assertEqual(parsed["trait_kind"], "InlineCeil")
            self.assertEqual(parsed["method"], "inline_div_ceil")
            self.assertEqual(parsed["direction"], "ceil")
            self.assertEqual(parsed["numerator"], [x])
            self.assertEqual(parsed["denominator"], d)
