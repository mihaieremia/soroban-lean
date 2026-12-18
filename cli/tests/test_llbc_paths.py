"""Tests for LLBC CFG, path enumeration, Result/? rollback, Option/match, panics, and loop summaries."""
import unittest
from pathlib import Path

from srbl_core import effect_records, keyed_drafts, llbc_effects, llbc_paths


def _ident(name):
    return {"Ident": [name, 0]}


def _fun(fid, name, body=None, is_local=True, arg_count=1, locals_extra=4):
    parts = [_ident(p) for p in name.split("::")]
    structured = None
    if body is not None:
        locs = [{"index": i, "name": f"arg{i}" if 1 <= i <= arg_count else None}
                for i in range(arg_count + locals_extra + 1)]
        structured = {"locals": {"arg_count": arg_count, "locals": locs}, "body": body}
    return {
        "def_id": fid,
        "item_meta": {"name": parts, "is_local": is_local},
        "body": {"Structured": structured} if structured is not None else None,
    }


def _block(*stmts):
    return {"statements": list(stmts)}


def _local(idx, ty=None):
    return {"kind": {"Local": idx}, "ty": ty}


def _copy(idx):
    return {"Copy": _local(idx)}


def _const_bool(val):
    return {"Const": {"Value": [100 + int(val), [{"Literal": {"Bool": val}}, None]]}}


def _const_int(val, ty="u32"):
    return {"Const": {"Value": [200 + val, [{"Literal": {"Scalar": {"Unsigned": [ty, str(val)]}}}, None]]}}


def _assign_const(idx, const):
    return {"kind": {"Assign": [_local(idx), {"Use": const}]}}


def _assign_local(dst, src):
    return {"kind": {"Assign": [_local(dst), {"Use": _copy(src)}]}}


def _call(fid, args, dest):
    return {"kind": {"Call": {"call": {"func": {"Regular": {"kind": {"Fun": fid}}}, "args": args},
                              "dest": _local(dest)}}}


def _switch_val(idx, cases, branches, fallback=None):
    return {"kind": {"Switch": {
        "data": {"scrutinee": {"Value": _copy(idx)}, "branches": cases, "fallback": fallback},
        "branches": branches,
    }}}


def _switch_disc(idx, adt_id, cases, branches, fallback=None):
    br = [([{"Discriminant": [{"id": adt_id}, v]}, None], b) for v, b in cases]
    # Wrap case values as Charon Value records
    wrapped = [({"Value": [900 + k, val]}, idx_b) for k, (val, idx_b) in enumerate(br)]
    return {"kind": {"Switch": {
        "data": {"scrutinee": {"Discriminant": _local(idx)}, "branches": wrapped, "fallback": fallback},
        "branches": branches,
    }}}


def _ret():
    return {"kind": "Return"}


def _panic():
    return {"kind": "Panic"}


def _assert(idx, expected=True):
    return {"kind": {"Assert": {"assert": {"cond": _copy(idx), "expected": expected}}}}


def _loop(*stmts):
    return {"kind": {"Loop": _block(*stmts)}}


def _break(depth=0):
    return {"kind": {"Break": depth}}


def _base_llbc(funs, types=None):
    std_funs = [
        _fun(1, "soroban_sdk::env::{soroban_sdk::env::Env}::storage", is_local=False),
        _fun(2, "soroban_sdk::storage::{soroban_sdk::storage::Storage}::persistent", is_local=False),
        _fun(3, "soroban_sdk::storage::{soroban_sdk::storage::Persistent}::get", is_local=False),
        _fun(4, "soroban_sdk::storage::{soroban_sdk::storage::Persistent}::set", is_local=False),
        _fun(5, "core::result::branch", is_local=False),
        _fun(6, "core::result::from_residual", is_local=False),
        _fun(7, "core::option::branch", is_local=False),
        _fun(8, "core::option::from_residual", is_local=False),
        _fun(9, "soroban_sdk::unwrap::{impl}::unwrap_optimized", is_local=False),
        _fun(10, "soroban_sdk::env::{soroban_sdk::env::Env}::panic_with_error", is_local=False),
        _fun(11, "soroban_sdk::events::{soroban_sdk::events::Events}::publish", is_local=False),
        _fun(12, "soroban_sdk::env::{soroban_sdk::env::Env}::events", is_local=False),
    ]
    std_types = [
        {"def_id": 1, "item_meta": {"name": [_ident("Option")]},
         "kind": {"Enum": [{"name": "None", "fields": []}, {"name": "Some", "fields": [{"name": None}]}]}},
        {"def_id": 2, "item_meta": {"name": [_ident("Result")]},
         "kind": {"Enum": [{"name": "Ok", "fields": [{"name": None}]}, {"name": "Err", "fields": [{"name": None}]}]}},
        {"def_id": 3, "item_meta": {"name": [_ident("ControlFlow")]},
         "kind": {"Enum": [{"name": "Continue", "fields": [{"name": None}]}, {"name": "Break", "fields": [{"name": None}]}]}},
    ]
    return {
        "files": [],
        "type_decls": std_types + list(types or []),
        "fun_decls": std_funs + list(funs),
        "global_decls": [],
        "trait_impls": [],
    }


def _case_bool(val, idx):
    return ({"Value": [800 + int(val), [{"Literal": {"Bool": val}}, None]]}, idx)


def _case_int(val, idx):
    return ({"Value": [850 + val, [{"Literal": {"Scalar": {"Unsigned": ["u32", str(val)]}}}, None]]}, idx)


class TestLlbcPaths(unittest.TestCase):
    def test_cfg_builder_captures_switch_loop_and_assert(self):
        body = _block(
            _assert(1, True),
            _switch_val(1, [_case_bool(True, 0)], [_block(_loop(_break(0))), _block(_panic())], fallback=1),
            _ret(),
        )
        cfg = llbc_paths.build_cfg(body)
        kinds = [n["kind"] for n in cfg["nodes"]]
        self.assertIn("switch:value", kinds)
        self.assertIn("loop_head", kinds)
        self.assertIn("panic", kinds)
        self.assertIn("return", kinds)

    def test_mid_body_guard_splits_paths_with_conditions(self):
        # fn run(env, id): s = get(env, id); if id { return; } set(env, id, s)
        body = _block(
            _call(1, [_copy(1)], 3),
            _call(2, [_copy(3)], 4),
            _call(3, [_copy(4), _copy(2)], 5),
            _switch_val(2, [_case_bool(True, 0)], [_block(_ret()), _block(_call(4, [_copy(4), _copy(2), _copy(5)], 0), _ret())], fallback=1),
        )
        prog = llbc_paths.Program(_base_llbc([_fun(100, "p::run", body, arg_count=2, locals_extra=5)]))
        res = llbc_paths.enumerate_paths(prog, 100)
        self.assertEqual(res["status"], "extracted")
        self.assertEqual(len(res["paths"]), 2)
        p0, p1 = res["paths"]
        self.assertEqual(p0["conditions"], [{"term": {"arg": "arg2"}, "equals": True}])
        self.assertEqual([e["effect"] for e in p0["effects"]], ["read"])
        self.assertEqual(p1["conditions"], [{"term": {"arg": "arg2"}, "not_in": [True]}])
        self.assertEqual([e["effect"] for e in p1["effects"]], ["read", "write"])

    def test_option_match_splits_some_and_none(self):
        # v = get(env, id); match v { None => set(env, id, 0), Some(x) => set(env, id, x) }
        body = _block(
            _call(1, [_copy(1)], 3),
            _call(2, [_copy(3)], 4),
            _call(3, [_copy(4), _copy(2)], 5),
            _assign_const(6, _const_int(0)),
            _switch_disc(5, 1, [(0, 0), (1, 1)], [
                _block(_call(4, [_copy(4), _copy(2), _copy(6)], 0), _ret()),
                _block(_call(4, [_copy(4), _copy(2), _copy(5)], 0), _ret()),
            ]),
        )
        prog = llbc_paths.Program(_base_llbc([_fun(100, "p::opt_match", body, arg_count=2, locals_extra=6)]))
        res = llbc_paths.enumerate_paths(prog, 100)
        self.assertEqual(res["status"], "extracted")
        self.assertEqual(len(res["paths"]), 2)
        self.assertEqual(res["paths"][0]["conditions"][0]["equals"], "None")
        self.assertEqual(res["paths"][1]["conditions"][0]["equals"], "Some")

    def test_panicking_arm_and_assert_produce_failure_edges(self):
        body = _block(
            _assert(2, True),
            _call(1, [_copy(1)], 3),
            _call(2, [_copy(3)], 4),
            _switch_val(2, [_case_int(1, 0)], [
                _block(_call(4, [_copy(4), _copy(2), _copy(2)], 0), _call(10, [_copy(1)], 0), _panic()),
                _block(_call(4, [_copy(4), _copy(2), _copy(2)], 0), _ret()),
            ], fallback=1),
        )
        prog = llbc_paths.Program(_base_llbc([_fun(100, "p::guard_panic", body, arg_count=2, locals_extra=5)]))
        res = llbc_paths.enumerate_paths(prog, 100)
        self.assertEqual(res["status"], "extracted")
        # 1 assert-panic + 1 branch-panic = 2 panicking paths; 1 ok path
        self.assertEqual(res["panicking_paths"], 2)
        self.assertEqual(len(res["paths"]), 1)
        self.assertEqual(res["paths"][0]["outcome"], "ok")

    def test_unwrap_optimized_splits_ok_and_panic(self):
        body = _block(
            _call(1, [_copy(1)], 3),
            _call(2, [_copy(3)], 4),
            _call(3, [_copy(4), _copy(2)], 5),
            _call(9, [_copy(5)], 6),
            _call(4, [_copy(4), _copy(2), _copy(6)], 0),
            _ret(),
        )
        prog = llbc_paths.Program(_base_llbc([_fun(100, "p::unw", body, arg_count=2, locals_extra=6)]))
        res = llbc_paths.enumerate_paths(prog, 100)
        self.assertEqual(res["status"], "extracted")
        self.assertEqual(res["panicking_paths"], 1)
        self.assertEqual(len(res["paths"]), 1)
        self.assertEqual(res["paths"][0]["conditions"],
                         [{"term": {"discriminant": {"read": 0}}, "not_in": ["None", "Err"]}])

    def test_result_try_rollback_and_ok_paths(self):
        # helper(env, id) -> Result<u32, Error> (external or local); cf = branch(r);
        # Continue => set(env, id, cf.0), return Ok(cf.0); Break => from_residual(cf.0), return Err
        body = _block(
            _call(101, [_copy(1), _copy(2)], 3),
            _call(5, [_copy(3)], 4),
            _switch_disc(4, 3, [(0, 0), (1, 1)], [
                _block(
                    _call(1, [_copy(1)], 5),
                    _call(2, [_copy(5)], 6),
                    _call(4, [_copy(6), _copy(2), _copy(4)], 0),
                    _assign_local(0, 4),
                    _ret(),
                ),
                _block(
                    _call(6, [_copy(4)], 0),
                    _ret(),
                ),
            ]),
        )
        helper = _fun(101, "ext::checked_read", is_local=False)
        prog = llbc_paths.Program(_base_llbc([helper, _fun(100, "p::try_ep", body, arg_count=2, locals_extra=6)]))
        res = llbc_paths.enumerate_paths(prog, 100)
        self.assertEqual(res["status"], "extracted")
        self.assertEqual(len(res["paths"]), 2)
        ok_p, err_p = res["paths"]
        self.assertEqual(ok_p["outcome"], "ok")
        self.assertEqual(ok_p["conditions"][0]["equals"], "Ok")
        self.assertEqual([e["effect"] for e in ok_p["effects"]], ["write"])
        self.assertEqual(err_p["outcome"], "err")
        self.assertEqual(err_p["conditions"][0]["equals"], "Err")
        # Rollback edge must NOT leak Ok-path writes!
        self.assertEqual(err_p["effects"], [])

    def test_pure_loop_summarizes_and_havocs_accumulator(self):
        # sum = 0; loop { sum = 1; break; }; set(env, id, sum)
        body = _block(
            _assign_const(3, _const_int(0)),
            _loop(_assign_const(3, _const_int(1)), _break(0)),
            _call(1, [_copy(1)], 4),
            _call(2, [_copy(4)], 5),
            _call(4, [_copy(5), _copy(2), _copy(3)], 0),
            _ret(),
        )
        prog = llbc_paths.Program(_base_llbc([_fun(100, "p::pure_loop", body, arg_count=2, locals_extra=5)]))
        res = llbc_paths.enumerate_paths(prog, 100)
        self.assertEqual(res["status"], "extracted")
        self.assertEqual(res["issues"], [])
        writes = [e for e in res["paths"][0]["effects"] if e["effect"] == "write"]
        self.assertEqual(len(writes), 1)
        # Accumulator must be havoced, not stale 0 or 1!
        self.assertEqual(writes[0]["value"].get("opaque"), "loop_value")

    def test_storage_writing_loop_fails_closed(self):
        # loop { set(env, id, 1); break; }
        body = _block(
            _call(1, [_copy(1)], 3),
            _call(2, [_copy(3)], 4),
            _loop(_call(4, [_copy(4), _copy(2), _copy(2)], 0), _break(0)),
            _ret(),
        )
        prog = llbc_paths.Program(_base_llbc([_fun(100, "p::write_loop", body, arg_count=2, locals_extra=5)]))
        res = llbc_paths.enumerate_paths(prog, 100)
        self.assertEqual(res["issues"], ["loop_writes_storage"])
        opaques = [e for e in res["paths"][0]["effects"] if e["effect"] == "opaque"]
        self.assertTrue(opaques and opaques[0]["may_write"])
        self.assertIsNone(opaques[0]["loop_summary"])

    def test_path_cap_fails_closed(self):
        # 5 sequential pure diamond branches merge into 1 state via _merge_diamond
        stmts_diamond = [_switch_val(2, [_case_int(k, 0)], [_block(), _block()], fallback=1) for k in range(6)]
        stmts_diamond.append(_ret())
        prog_diamond = llbc_paths.Program(_base_llbc([_fun(100, "p::diamond", _block(*stmts_diamond), arg_count=2, locals_extra=2)]))
        res_diamond = llbc_paths.enumerate_paths(prog_diamond, 100)
        self.assertEqual(res_diamond["status"], "extracted")
        self.assertEqual(len(res_diamond["paths"]), 1)

        # Distinct storage writes on independent params prevent diamond merging:
        # 8 branches => 2^8 = 256 <= MAX_PATHS (full enumeration)
        def _distinct_switches(count):
            out = [
                _call(1, [_copy(1)], 12),
                _call(2, [_copy(12)], 13),
            ]
            for k in range(count):
                cond_var = 2 + k
                c0 = 14 + 2 * k
                c1 = 15 + 2 * k
                out.append(_switch_val(cond_var, [_case_int(k, 0)], [
                    _block(_assign_const(c0, _const_int(k + 1)), _call(4, [_copy(13), _copy(2), _copy(c0)], 0)),
                    _block(_assign_const(c1, _const_int(k + 100)), _call(4, [_copy(13), _copy(2), _copy(c1)], 0)),
                ], fallback=1))
            out.append(_ret())
            return out

        stmts_256 = _distinct_switches(8)
        prog_256 = llbc_paths.Program(_base_llbc([_fun(100, "p::ok256", _block(*stmts_256), arg_count=11, locals_extra=24)]))
        res_256 = llbc_paths.enumerate_paths(prog_256, 100)
        self.assertEqual(res_256["status"], "extracted")
        self.assertFalse(res_256.get("path_summarized"))
        self.assertEqual(len(res_256["paths"]), 256)

        # 9 distinct-write branches => 2^9 = 512 > MAX_PATHS (256) -> bounded CFG summarization
        stmts_512 = _distinct_switches(9)
        prog_512 = llbc_paths.Program(_base_llbc([_fun(100, "p::many", _block(*stmts_512), arg_count=11, locals_extra=24)]))
        res_512 = llbc_paths.enumerate_paths(prog_512, 100)
        self.assertEqual(res_512["status"], "extracted")
        self.assertTrue(res_512.get("path_summarized"))
        self.assertEqual(len(res_512["paths"]), 1)
        self.assertTrue(res_512["paths"][0].get("path_summarized"))
        writes = [e for e in res_512["paths"][0]["effects"] if e["effect"] == "write"]
        self.assertEqual(len(writes), 18)

    def test_close_preserves_scalars_at_zero_budget(self):
        st = llbc_effects._State()
        self.assertEqual(llbc_paths._close(42, st, _budget=[0]), 42)
        self.assertEqual(llbc_paths._close("keep", st, _budget=[1]), "keep")
        closed = llbc_paths._close({"scalar": 7, "nested": {"x": 1}}, st, _budget=[2])
        self.assertEqual(closed["scalar"], 7)
        self.assertEqual(closed["nested"], {"opaque": "deep term"})

    def test_real_pool_llbc_loops_and_try(self):
        llbc_path = Path("/home/truststaking/.cache/lending-audit-harness/srbl/work-90NllZ/run/scan/pool/native/contract.llbc")
        if not llbc_path.exists():
            self.skipTest("cached pool contract.llbc not present")
        import json
        data = json.loads(llbc_path.read_text())["translated"]
        prog = llbc_paths.Program(data)
        # 882: compound_interest (pure math loop)
        res_882 = llbc_paths.enumerate_paths(prog, 882)
        self.assertEqual(res_882["status"], "extracted", res_882)
        self.assertEqual(res_882["issues"], [])
        # 70: emit_market_state_batch (event-emitting loop, no storage writes)
        res_70 = llbc_paths.enumerate_paths(prog, 70)
        self.assertEqual(res_70["status"], "extracted", res_70)
        # 1532: div_ceil_i128 (uses core::option::branch + from_residual)
        res_1532 = llbc_paths.enumerate_paths(prog, 1532)
        self.assertEqual(res_1532["status"], "extracted", res_1532)
        outcomes = {p["outcome"] for p in res_1532["paths"]}
        self.assertIn("ok", outcomes)
        self.assertIn("err", outcomes)

    def test_llbc_effects_result_try_rollback_and_accesses(self):
        body = _block(
            _call(101, [_copy(1), _copy(2)], 3),
            _call(5, [_copy(3)], 4),
            _switch_disc(4, 3, [(0, 0), (1, 1)], [
                _block(
                    _call(1, [_copy(1)], 5),
                    _call(2, [_copy(5)], 6),
                    _call(4, [_copy(6), _copy(2), _copy(4)], 0),
                    _assign_local(0, 4),
                    _ret(),
                ),
                _block(_call(6, [_copy(4)], 0), _ret()),
            ]),
        )
        helper = _fun(101, "ext::checked_read", is_local=False)
        ep = llbc_effects.extract_llbc(
            _base_llbc([helper, _fun(100, "p::try_ep", body, arg_count=2, locals_extra=6)]),
            {"try_ep": 100},
        )["try_ep"]
        self.assertEqual(ep["status"], "extracted")
        self.assertEqual([p["outcome"] for p in ep["paths"]], ["ok", "err"])
        self.assertEqual(ep["paths"][1]["effects"], [])
        self.assertEqual(llbc_effects.accesses(ep), {("set", "?")})

    def test_llbc_effects_loop_summary_and_fail_closed(self):
        pure = _block(
            _assign_const(3, _const_int(0)),
            _loop(_assign_const(3, _const_int(1)), _break(0)),
            _call(1, [_copy(1)], 4),
            _call(2, [_copy(4)], 5),
            _call(4, [_copy(5), _copy(2), _copy(3)], 0),
            _ret(),
        )
        write_loop = _block(
            _call(1, [_copy(1)], 3),
            _call(2, [_copy(3)], 4),
            _loop(_call(4, [_copy(4), _copy(2), _copy(2)], 0), _break(0)),
            _ret(),
        )
        res = llbc_effects.extract_llbc(
            _base_llbc([
                _fun(100, "p::pure", pure, arg_count=2, locals_extra=5),
                _fun(101, "p::wloop", write_loop, arg_count=2, locals_extra=5),
            ]),
            {"pure": 100, "wloop": 101},
        )
        self.assertEqual(res["pure"]["issues"], [])
        writes = [e for e in res["pure"]["paths"][0]["effects"] if e["effect"] == "write"]
        self.assertEqual(writes[0]["value"].get("opaque"), "loop_value")
        self.assertEqual(res["wloop"]["issues"], ["loop_writes_storage"])

    def test_llbc_effects_unwrap_optimized_splits_panic(self):
        body = _block(
            _call(1, [_copy(1)], 3),
            _call(2, [_copy(3)], 4),
            _call(3, [_copy(4), _copy(2)], 5),
            _call(9, [_copy(5)], 6),
            _call(4, [_copy(4), _copy(2), _copy(6)], 0),
            _ret(),
        )
        ep = llbc_effects.extract_llbc(
            _base_llbc([_fun(100, "p::unw", body, arg_count=2, locals_extra=6)]),
            {"unw": 100},
        )["unw"]
        self.assertEqual(ep["status"], "extracted")
        self.assertEqual(ep["panicking_paths"], 1)
        self.assertEqual(len(ep["paths"]), 1)

    def test_for_each_loop_produces_summary_and_accesses(self):
        # Iterator-style loop (Switch with Break 0 arm) that writes storage -> for_each summary
        body = _block(
            _call(1, [_copy(1)], 3),
            _call(2, [_copy(3)], 4),
            _loop(
                _switch_val(2, [_case_bool(True, 0)], [_block(_break(0)), _block()], fallback=1),
                _call(4, [_copy(4), _copy(2), _copy(2)], 0),
            ),
            _ret(),
        )
        ep = llbc_effects.extract_llbc(
            _base_llbc([_fun(100, "p::for_each_w", body, arg_count=2, locals_extra=5)]),
            {"for_each_w": 100},
        )["for_each_w"]
        self.assertEqual(ep["status"], "extracted")
        self.assertEqual(ep["issues"], [])
        loops = [e for e in ep["paths"][0]["effects"] if e.get("effect") == "loop"]
        self.assertEqual(len(loops), 1)
        self.assertEqual(loops[0]["summary"]["kind"], "for_each")
        self.assertEqual(len(loops[0]["summary"]["written_keys"]), 1)
        self.assertEqual(llbc_effects.accesses(ep), {("set", "?")})

    def test_fndef_const_in_call_mut(self):
        fn_mut = _fun(13, "core::ops::function::FnMut::call_mut", is_local=False)
        worker = _fun(101, "p::worker", _block(
            _call(1, [_copy(1)], 3),
            _call(2, [_copy(3)], 4),
            _call(4, [_copy(4), _copy(2), _copy(2)], 0),
            _ret(),
        ), arg_count=2, locals_extra=4)
        fndef_const = {"Const": {"Value": [700, [{"FnDef": {"kind": {"Fun": 101}, "generics": {}}}, None]]}}
        caller = _fun(100, "p::caller", _block(
            {"kind": {"Assign": [_local(3), {"Aggregate": [{"Adt": [{"builtin": "Tuple"}, 0, []]}, [_copy(1), _copy(2)]]}]}},
            _call(13, [fndef_const, _copy(3)], 0),
            _ret(),
        ), arg_count=2, locals_extra=4)
        ep = llbc_effects.extract_llbc(_base_llbc([fn_mut, worker, caller]), {"caller": 100})["caller"]
        self.assertEqual(ep["status"], "extracted")
        self.assertEqual(ep["issues"], [])
        self.assertEqual(llbc_effects.accesses(ep), {("set", "?")})

    def test_dedup_states_in_block(self):
        # 7 consecutive switches where both branches assign the same constant -> 128 > 64 states deduplicated
        switches = [
            _switch_val(1, [_case_bool(True, 0)], [
                _block({"kind": {"Assign": [_local(2), _const_int(1)]}}),
                _block({"kind": {"Assign": [_local(2), _const_int(1)]}}),
            ], fallback=1)
            for _ in range(7)
        ]
        body = _block(
            *switches,
            _call(1, [_copy(1)], 3),
            _call(2, [_copy(3)], 4),
            _call(4, [_copy(4), _copy(2), _copy(2)], 0),
            _ret(),
        )
        ep = llbc_effects.extract_llbc(
            _base_llbc([_fun(100, "p::dedup", body, arg_count=2, locals_extra=4)]),
            {"dedup": 100},
        )["dedup"]
        self.assertEqual(ep["status"], "extracted")
        self.assertEqual(ep["issues"], [])
        self.assertLess(len(ep["paths"]), 128)

    def test_endpoint_step_budget_fails_closed(self):
        # Exceeding MAX_STEPS in full path enumeration falls back to bounded _cfg_summarize_endpoint.
        stmts = [{"kind": {"Assign": [_local(2), _const_int(1)]}} for _ in range(10)]
        stmts.append(_ret())
        llbc = _base_llbc([_fun(100, "p::budget", _block(*stmts), arg_count=1, locals_extra=3)])
        old_steps = llbc_effects.MAX_STEPS
        llbc_effects.MAX_STEPS = 5
        try:
            ep = llbc_effects.extract_llbc(llbc, {"budget": 100})["budget"]
        finally:
            llbc_effects.MAX_STEPS = old_steps
        self.assertEqual(ep["status"], "extracted")
        self.assertTrue(ep.get("path_summarized"))
        self.assertEqual(len(ep["paths"]), 1)
        self.assertTrue(ep["paths"][0].get("path_summarized"))

    def test_helper_return_dedup_collapses_identical_states(self):
        # Inner helper (depth > 0) with 2 switches returning identical tuple/effects -> collapsed to 1 state
        helper_body = _block(
            _switch_val(1, [_case_bool(True, 0)], [
                _block({"kind": {"Assign": [_local(2), _const_int(1)]}}),
                _block({"kind": {"Assign": [_local(2), _const_int(1)]}}),
            ], fallback=1),
            _switch_val(1, [_case_bool(True, 0)], [
                _block({"kind": {"Assign": [_local(2), _const_int(1)]}}),
                _block({"kind": {"Assign": [_local(2), _const_int(1)]}}),
            ], fallback=1),
            _ret(),
        )
        helper = _fun(101, "p::helper", helper_body, arg_count=1, locals_extra=3)
        caller_body = _block(
            _call(101, [_copy(1)], 3),
            _call(101, [_copy(1)], 4),
            _call(1, [_copy(1)], 5),
            _call(2, [_copy(5)], 6),
            _call(4, [_copy(6), _copy(2), _copy(2)], 0),
            _ret(),
        )
        ep = llbc_effects.extract_llbc(
            _base_llbc([helper, _fun(100, "p::caller", caller_body, arg_count=2, locals_extra=6)]),
            {"caller": 100},
        )["caller"]
        self.assertEqual(ep["status"], "extracted")
        self.assertEqual(ep["issues"], [])
        self.assertEqual(len(ep["paths"]), 1)

    def test_for_each_loop_item_ctor_keyed_draft(self):
        # for_each loop using UnwrappedIter::next + Ctor struct update -> keyed_member_reconciliation
        iter_next = _fun(14, "soroban_sdk::iter::UnwrappedIter::next", is_local=False)
        checked_add = _fun(15, "core::num::impl::checked_add", is_local=False)
        unwrap = _fun(16, "core::option::Option::unwrap", is_local=False)
        datakey_ty = {"Adt": {"id": 800}}
        state_ty = {"Adt": {"id": 801}}
        entry_ty = {"Adt": {"id": 802}}
        body = _block(
            _call(1, [_copy(1)], 3),
            _call(2, [_copy(3)], 4),
            _loop(
                _call(14, [_copy(2)], 5),
                _switch_val(5, [_case_bool(True, 0)], [_block(_break(0)), _block()], fallback=1),
                {"kind": {"Assign": [_local(6, entry_ty), {"Use": _copy(5)}]}},
                {"kind": {"Assign": [_local(7), {"Use": {"Copy": {"kind": {"Projection": [_local(6, entry_ty), {"Field": [{"Adt": [802, None]}, 0]}]}, "ty": None}}}]}},
                {"kind": {"Assign": [_local(8), {"Use": {"Copy": {"kind": {"Projection": [_local(6, entry_ty), {"Field": [{"Adt": [802, None]}, 1]}]}, "ty": None}}}]}},
                {"kind": {"Assign": [_local(9, datakey_ty), {"Aggregate": [{"Adt": [{"id": 800}, 0, []]}, [_copy(7)]]}]}},
                _call(3, [_copy(4), _copy(9)], 10),
                {"kind": {"Assign": [_local(11), {"Use": {"Copy": {"kind": {"Projection": [_local(10, state_ty), {"Field": [{"Adt": [801, None]}, 0]}]}, "ty": None}}}]}},
                {"kind": {"Assign": [_local(15), {"Use": {"Copy": {"kind": {"Projection": [_local(10, state_ty), {"Field": [{"Adt": [801, None]}, 1]}]}, "ty": None}}}]}},
                _call(15, [_copy(11), _copy(8)], 12),
                _call(16, [_copy(12)], 13),
                {"kind": {"Assign": [_local(14, state_ty), {"Aggregate": [{"Adt": [{"id": 801}, 0, []]}, [_copy(13), _copy(15)]]}]}},
                _call(4, [_copy(4), _copy(9), _copy(14)], 0),
            ),
            _ret(),
        )
        llbc = _base_llbc([iter_next, checked_add, unwrap, _fun(100, "p::batch_supply", body, arg_count=2, locals_extra=15)])
        llbc["type_decls"] = [
            {
                "def_id": 800,
                "item_meta": {"name": [_ident("p"), _ident("DataKey")]},
                "kind": {"Enum": [{"name": "State", "fields": [{"name": None, "ty": {"Literal": {"Int": "I128"}}}]}]},
            },
            {
                "def_id": 801,
                "item_meta": {"name": [_ident("p"), _ident("PoolState")]},
                "kind": {"Struct": [
                    {"name": "cash", "ty": {"Literal": {"Int": "I128"}}},
                    {"name": "last_timestamp", "ty": {"Literal": {"Int": "I128"}}},
                ]},
            },
            {
                "def_id": 802,
                "item_meta": {"name": [_ident("p"), _ident("Entry")]},
                "kind": {"Struct": [
                    {"name": "asset", "ty": {"Literal": {"Int": "I128"}}},
                    {"name": "amount", "ty": {"Literal": {"Int": "I128"}}},
                ]},
            },
        ]
        ep = llbc_effects.extract_llbc(llbc, {"batch_supply": 100})["batch_supply"]
        self.assertEqual(ep["status"], "extracted")
        self.assertEqual(ep["issues"], [])
        expanded = llbc_effects.records(ep)
        self.assertTrue(expanded)
        _, recs = expanded[0]
        row = {
            "inputs": {p: "Struct" for p in ep["params"]} | {"entry": "Struct"},
            "local_types": {"r0": "PoolState"},
            "record_members": ep.get("record_members", {}),
            "effects": [effect_records.to_dict(r) for r in recs],
            "output": None,
            "untyped_client_calls": 0,
        }
        fields = {"State": {"storage": "persistent", "key": "State", "type": "PoolState"}}
        goals = list(keyed_drafts.goals(row, fields))
        self.assertEqual(len(goals), 1)
        predicate, _ = goals[0]
        self.assertEqual(predicate["operation"], "keyed_member_reconciliation")
        self.assertEqual(predicate["collection"]["member"], "cash")

    def test_close_resolves_nested_ref_chain(self):
        st = llbc_effects._State()
        st.memory = {1: {"ref": [2, []]}, 2: {"arg": "amount"}}
        self.assertEqual(llbc_paths._close({"ref": [1, []]}, st), {"arg": "amount"})

    def test_linear_extractor_preserves_loop_writes_storage(self):
        # Path-capped endpoint containing a storage-writing loop keeps loop_writes_storage issue.
        def _distinct_switches(count):
            out = [_call(1, [_copy(1)], 12), _call(2, [_copy(12)], 13)]
            for k in range(count):
                cond_var = 2 + k
                c0 = 14 + 2 * k
                c1 = 15 + 2 * k
                out.append(_switch_val(cond_var, [_case_int(k, 0)], [
                    _block(_assign_const(c0, _const_int(k + 1)), _call(4, [_copy(13), _copy(2), _copy(c0)], 0)),
                    _block(_assign_const(c1, _const_int(k + 100)), _call(4, [_copy(13), _copy(2), _copy(c1)], 0)),
                ], fallback=1))
            out.append(_loop(_call(4, [_copy(13), _copy(2), _copy(2)], 0), _break(0)))
            out.append(_ret())
            return out

        stmts = _distinct_switches(9)
        prog = llbc_paths.Program(_base_llbc([_fun(100, "p::loop_cap", _block(*stmts), arg_count=11, locals_extra=24)]))
        res = llbc_paths.enumerate_paths(prog, 100)
        self.assertEqual(res["status"], "extracted")
        self.assertTrue(res.get("path_summarized"))
        self.assertIn("loop_writes_storage", res["issues"])


if __name__ == "__main__":
    unittest.main()
