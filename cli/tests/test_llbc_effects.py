"""Unit tests for the LLBC effect extractor (SPEC: srbl-llbc-effects-v1)."""
import tempfile
import unittest
from pathlib import Path

from srbl_core import effect_records, llbc_effects


def _ident(name):
    return {"Ident": [name, 0]}


def _impl_name(crate, ty_name, method):
    return [_ident(crate), {"Impl": {"Ty": {"Adt": {"id": 10}}}}, _ident(method)]


def _fun(def_id, path_parts, arg_count=1, statements=None, is_local=True, name_override=None):
    name = name_override if name_override is not None else [_ident(p) for p in path_parts]
    locals_list = [{"index": i, "name": f"arg{i}" if i > 0 else "ret"} for i in range(arg_count + 1)]
    body = ({"Structured": {"locals": {"arg_count": arg_count, "locals": locals_list},
                            "body": {"statements": statements or []}}}
            if statements is not None else "Opaque")
    return {
        "def_id": def_id,
        "item_meta": {"name": name, "is_local": is_local, "span": {"Untagged": {"data": {}}}},
        "body": body,
    }


def _place(local_idx):
    return {"kind": {"Local": local_idx}, "ty": {"Literal": "Unit"}}


def _copy(local_idx):
    return {"Copy": [_place(local_idx)]}


def _const_int(val, ty="I128"):
    return {"Const": {"Value": [0, [{"Literal": {"Scalar": {"Signed": [ty, str(val)]}}}, {"Literal": "Int"}]]}}


def _call_stmt(dest, fid, args):
    return {"kind": {"Call": {"dest": _place(dest), "call": {"func": {"Regular": {"kind": {"Fun": fid}}}, "args": args}}}}


def _assign(dest, rvalue):
    return {"kind": {"Assign": [_place(dest), rvalue]}}


def _ret():
    return {"kind": "Return"}


class LlbcEffectsTest(unittest.TestCase):
    def _base_llbc(self, funs, types=None):
        return {
            "files": [],
            "type_decls": types or [],
            "global_decls": [],
            "trait_impls": [],
            "fun_decls": funs,
        }

    def test_storage_token_auth_event_and_to_records(self):
        types = [
            {"def_id": 100, "item_meta": {"name": [_ident("contract"), _ident("DataKey")]},
             "kind": {"Enum": [{"name": "Balance", "fields": [{"name": "0"}]}]}},
            {"def_id": 101, "item_meta": {"name": [_ident("soroban_sdk"), _ident("storage"), _ident("Storage")]},
             "kind": {"Struct": []}},
            {"def_id": 102, "item_meta": {"name": [_ident("soroban_sdk"), _ident("storage"), _ident("Persistent")]},
             "kind": {"Struct": []}},
            {"def_id": 103, "item_meta": {"name": [_ident("soroban_sdk"), _ident("env"), _ident("Env")]},
             "kind": {"Struct": []}},
            {"def_id": 104, "item_meta": {"name": [_ident("soroban_sdk"), _ident("address"), _ident("Address")]},
             "kind": {"Struct": []}},
            {"def_id": 105, "item_meta": {"name": [_ident("soroban_sdk"), _ident("token"), _ident("TokenClient")]},
             "kind": {"Struct": []}},
            {"def_id": 106, "item_meta": {"name": [_ident("soroban_sdk"), _ident("events"), _ident("Events")]},
             "kind": {"Struct": []}},
        ]
        def impl_fn(fid, ty_id, mod_parts, method):
            return _fun(fid, [], is_local=False, name_override=[
                *[_ident(p) for p in mod_parts], {"Impl": {"Ty": {"skip_binder": {"Adt": {"id": ty_id}}}}}, _ident(method)])

        funs = [
            impl_fn(10, 103, ["soroban_sdk", "env"], "storage"),
            impl_fn(11, 101, ["soroban_sdk", "storage"], "persistent"),
            impl_fn(12, 102, ["soroban_sdk", "storage"], "get"),
            impl_fn(13, 102, ["soroban_sdk", "storage"], "set"),
            impl_fn(14, 102, ["soroban_sdk", "storage"], "extend_ttl"),
            impl_fn(15, 104, ["soroban_sdk", "address"], "require_auth"),
            impl_fn(16, 105, ["soroban_sdk", "token"], "new"),
            impl_fn(17, 105, ["soroban_sdk", "token"], "transfer"),
            impl_fn(18, 103, ["soroban_sdk", "env"], "current_contract_address"),
            impl_fn(19, 103, ["soroban_sdk", "env"], "events"),
            impl_fn(20, 106, ["soroban_sdk", "events"], "publish"),
            # Endpoint: deposit(env=1, token=2, user=3, amount=4)
            _fun(1, ["contract", "deposit"], arg_count=4, statements=[
                _call_stmt(5, 15, [_copy(3)]),                                  # user.require_auth()
                _call_stmt(6, 10, [_copy(1)]),                                  # env.storage()
                _call_stmt(7, 11, [_copy(6)]),                                  # .persistent()
                _assign(8, {"Aggregate": [{"Adt": [{"id": 100}, 0, []]}, [_copy(3)]]}),  # DataKey::Balance(user)
                _call_stmt(9, 12, [_copy(7), _copy(8)]),                        # get -> read 0
                _assign(10, {"CheckedBinaryOp": [{"Add": "Checked"}, _copy(9), _copy(4)]}),
                _call_stmt(11, 13, [_copy(7), _copy(8), _copy(10)]),            # set
                _call_stmt(12, 14, [_copy(7), _copy(8), _const_int(100), _const_int(200)]),  # extend_ttl
                _call_stmt(13, 16, [_copy(1), _copy(2)]),                       # TokenClient::new
                _call_stmt(14, 18, [_copy(1)]),                                 # current_contract_address
                _call_stmt(15, 17, [_copy(13), _copy(3), _copy(14), _copy(4)]), # transfer(user, @pool, amount)
                _call_stmt(16, 19, [_copy(1)]),                                 # env.events()
                _call_stmt(17, 20, [_copy(16), _const_int(1), _copy(4)]),       # publish
                _ret(),
            ]),
        ]
        # Name args nicely
        for idx, nm in enumerate(("ret", "env", "token", "user", "amount")):
            funs[-1]["body"]["Structured"]["locals"]["locals"][idx]["name"] = nm

        res = llbc_effects.extract_llbc(self._base_llbc(funs, types), {"deposit": 1})
        ep = res["endpoints"]["deposit"] if "endpoints" in res else res["deposit"]
        self.assertEqual(ep["status"], "extracted")
        self.assertEqual(ep["issues"], [])
        self.assertEqual(len(ep["paths"]), 1)
        recs = llbc_effects.to_records(ep, ep["paths"][0])
        effect_records.validate([effect_records.to_dict(r) for r in recs])
        ops = [r.op for r in recs]
        self.assertEqual(ops, ["require_auth", "get", "set", "opaque", "token_call", "opaque"])
        self.assertEqual(recs[1], effect_records.Get(field="Balance", address="user", bind="r1"))
        self.assertEqual(recs[2], effect_records.Set(field="Balance", address="user", value="r1.checked_add(amount).unwrap()"))
        self.assertEqual(recs[4], effect_records.TokenCall(token="token", method="transfer", args="user,@pool,amount"))

    def test_branch_and_panic_filtering(self):
        funs = [
            _fun(1, ["contract", "guarded"], arg_count=1, statements=[
                {"kind": {"Switch": {
                    "data": {"scrutinee": {"Value": _copy(1)}, "branches": [[[{"Literal": {"Bool": True}}, None], 0]], "fallback": 1},
                    "branches": [
                        {"statements": [_assign(0, _const_int(1)), _ret()]},
                        {"statements": [{"kind": "Panic"}]},
                    ],
                }}},
            ]),
        ]
        res = llbc_effects.extract_llbc(self._base_llbc(funs), {"guarded": 1})
        ep = res["guarded"]
        self.assertEqual(ep["status"], "extracted")
        self.assertEqual(ep["panicking_paths"], 1)
        self.assertEqual(len(ep["paths"]), 1)
        self.assertEqual(ep["paths"][0]["conditions"], [{"term": {"arg": "arg1"}, "equals": 1}])

    def test_closure_and_map_ops(self):
        types = [
            {"def_id": 200, "item_meta": {"name": [_ident("contract"), _ident("closure")]},
             "src": {"Closure": {"info": {"closure_body": {"id": 2}, "kind": "FnOnce"}}},
             "kind": {"Struct": [{"name": "0"}]}},
            {"def_id": 201, "item_meta": {"name": [_ident("soroban_sdk"), _ident("map"), _ident("Map")]},
             "kind": {"Struct": []}},
        ]
        funs = [
            _fun(2, ["contract", "closure_body"], arg_count=2, statements=[
                _assign(0, {"BinaryOp": [{"Add": "Panic"}, _copy(1), _copy(2)]}),
                _ret(),
            ]),
            _fun(3, [], is_local=False, name_override=[
                _ident("core"), _ident("ops"), _ident("function"), _ident("FnOnce"), _ident("call_once")]),
            _fun(4, [], is_local=False, name_override=[
                _ident("soroban_sdk"), _ident("map"), {"Impl": {"Ty": {"skip_binder": {"Adt": {"id": 201}}}}}, _ident("new")]),
            _fun(5, [], is_local=False, name_override=[
                _ident("soroban_sdk"), _ident("map"), {"Impl": {"Ty": {"skip_binder": {"Adt": {"id": 201}}}}}, _ident("set")]),
            _fun(1, ["contract", "use_closure"], arg_count=2, statements=[
                _assign(3, {"Aggregate": [{"Adt": [{"id": 200}, 0, []]}, [_copy(1)]]}),
                _call_stmt(4, 3, [_copy(3), _copy(2)]),
                _call_stmt(5, 4, [_copy(1)]),
                _assign(6, {"Ref": {"place": _place(5), "kind": "Mut"}}),
                _call_stmt(0, 5, [_copy(6), _copy(1), _copy(4)]),
                _ret(),
            ]),
        ]
        res = llbc_effects.extract_llbc(self._base_llbc(funs, types), {"use_closure": 1})
        ep = res["use_closure"]
        self.assertEqual(ep["status"], "extracted")
        self.assertEqual(ep["issues"], [])

    def test_loop_fails_closed(self):
        funs = [_fun(1, ["contract", "loopy"], arg_count=0, statements=[{"kind": "Loop"}])]
        res = llbc_effects.extract_llbc(self._base_llbc(funs), {"loopy": 1})
        self.assertEqual(res["loopy"]["status"], "unsupported")
        self.assertEqual(res["loopy"]["issues"], ["loop"])

    def test_funs_names_parser(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "Funs.lean"
            p.write_text(
                '/-- [contract::{contract::Pool}::deposit]: Source ... -/\n'
                '@[rust_fun "contract::{contract::Pool}::deposit"]\n'
                'def contract.Pool.deposit (env : Env) : Result Unit := .ok ()\n\n'
                '@[rust_fun\n'
                '  "soroban_sdk::storage::{soroban_sdk::storage::Persistent}::get"]\n'
                'axiom soroban_sdk.storage.Persistent.get : Result Unit\n'
            )
            names = llbc_effects.funs_names(p)
            self.assertEqual(names["contract::{contract::Pool}::deposit"], "contract.Pool.deposit")
            self.assertEqual(names["soroban_sdk::storage::{soroban_sdk::storage::Persistent}::get"],
                             "soroban_sdk.storage.Persistent.get")

    def test_sdk26_ttl_limits_publish_event_max_ttl_and_token_allowance(self):
        types = [
            {"def_id": 300, "item_meta": {"name": [_ident("contract"), _ident("DataKey")]},
             "kind": {"Enum": [{"name": "Vault", "fields": []}]}},
            {"def_id": 301, "item_meta": {"name": [_ident("soroban_sdk"), _ident("storage"), _ident("Storage")]},
             "kind": {"Struct": []}},
            {"def_id": 302, "item_meta": {"name": [_ident("soroban_sdk"), _ident("storage"), _ident("Persistent")]},
             "kind": {"Struct": []}},
            {"def_id": 303, "item_meta": {"name": [_ident("soroban_sdk"), _ident("env"), _ident("Env")]},
             "kind": {"Struct": []}},
            {"def_id": 304, "item_meta": {"name": [_ident("soroban_sdk"), _ident("token"), _ident("TokenClient")]},
             "kind": {"Struct": []}},
            {"def_id": 305, "item_meta": {"name": [_ident("soroban_sdk"), _ident("events"), _ident("Events")]},
             "kind": {"Struct": []}},
        ]

        def impl_fn(fid, ty_id, mod_parts, method):
            return _fun(fid, [], is_local=False, name_override=[
                *[_ident(p) for p in mod_parts], {"Impl": {"Ty": {"skip_binder": {"Adt": {"id": ty_id}}}}}, _ident(method)])

        funs = [
            impl_fn(10, 303, ["soroban_sdk", "env"], "storage"),
            impl_fn(11, 301, ["soroban_sdk", "storage"], "persistent"),
            impl_fn(12, 301, ["soroban_sdk", "storage"], "max_ttl"),
            impl_fn(13, 302, ["soroban_sdk", "storage"], "extend_ttl_with_limits"),
            impl_fn(14, 303, ["soroban_sdk", "env"], "events"),
            impl_fn(15, 305, ["soroban_sdk", "events"], "publish_event"),
            impl_fn(16, 303, ["soroban_sdk", "env"], "ledger"),
            impl_fn(17, 304, ["soroban_sdk", "token"], "new"),
            impl_fn(18, 304, ["soroban_sdk", "token"], "allowance"),
            _fun(1, ["contract", "check_sdk26"], arg_count=3, statements=[
                _call_stmt(4, 10, [_copy(1)]),                                          # env.storage()
                _call_stmt(5, 12, [_copy(4)]),                                          # .max_ttl()
                _call_stmt(6, 11, [_copy(4)]),                                          # .persistent()
                _assign(7, {"Aggregate": [{"Adt": [{"id": 300}, 0, []]}, []]}),         # DataKey::Vault
                _call_stmt(8, 13, [_copy(6), _copy(7), _copy(5), _const_int(10), _const_int(20)]),
                _call_stmt(9, 14, [_copy(1)]),                                          # env.events()
                _call_stmt(10, 15, [_copy(9), _copy(7)]),                               # .publish_event(&ev)
                _call_stmt(11, 16, [_copy(1)]),                                         # env.ledger()
                _call_stmt(12, 17, [_copy(1), _copy(2)]),                               # TokenClient::new
                _call_stmt(0, 18, [_copy(12), _copy(2), _copy(3)]),                     # .allowance(from, spender)
                _ret(),
            ]),
        ]
        res = llbc_effects.extract_llbc(self._base_llbc(funs, types), {"check_sdk26": 1})
        ep = res["check_sdk26"]
        self.assertEqual(ep["status"], "extracted")
        self.assertEqual(ep["issues"], [])
        effects = ep["paths"][0]["effects"]
        self.assertEqual([e["effect"] for e in effects], ["ttl", "event", "token"])
        self.assertEqual(effects[2]["method"], "allowance")

    def test_event_trait_publish_try_token_and_deploy_ops(self):
        types = [
            {"def_id": 401, "item_meta": {"name": [_ident("soroban_sdk"), _ident("env"), _ident("Env")]},
             "kind": {"Struct": []}},
            {"def_id": 402, "item_meta": {"name": [_ident("soroban_sdk"), _ident("token"), _ident("TokenClient")]},
             "kind": {"Struct": []}},
            {"def_id": 403, "item_meta": {"name": [_ident("soroban_sdk"), _ident("deploy"), _ident("Deployer")]},
             "kind": {"Struct": []}},
            {"def_id": 404, "item_meta": {"name": [_ident("soroban_sdk"), _ident("deploy"), _ident("DeployerWithAddress")]},
             "kind": {"Struct": []}},
        ]

        def impl_fn(fid, ty_id, mod_parts, method):
            return _fun(fid, [], is_local=False, name_override=[
                *[_ident(p) for p in mod_parts], {"Impl": {"Ty": {"skip_binder": {"Adt": {"id": ty_id}}}}}, _ident(method)])

        funs = [
            _fun(10, ["soroban_sdk", "events", "Event", "publish"], arg_count=2, is_local=False),
            impl_fn(11, 402, ["soroban_sdk", "token"], "new"),
            impl_fn(12, 402, ["soroban_sdk", "token"], "try_decimals"),
            impl_fn(13, 401, ["soroban_sdk", "env"], "deployer"),
            impl_fn(14, 403, ["soroban_sdk", "deploy"], "with_current_contract"),
            impl_fn(15, 404, ["soroban_sdk", "deploy"], "deploy_contract"),
            _fun(1, ["contract", "deploy_and_emit"], arg_count=3, statements=[
                _call_stmt(4, 10, [_copy(3), _copy(1)]),            # Event::publish(&ev, &env)
                _call_stmt(5, 11, [_copy(1), _copy(2)]),            # TokenClient::new
                _call_stmt(6, 12, [_copy(5)]),                      # .try_decimals()
                _call_stmt(7, 13, [_copy(1)]),                      # env.deployer()
                _call_stmt(8, 14, [_copy(7), _copy(3)]),            # .with_current_contract(salt)
                _call_stmt(0, 15, [_copy(8), _copy(3), _copy(2)]),  # .deploy_contract(...)
                _ret(),
            ]),
        ]
        res = llbc_effects.extract_llbc(self._base_llbc(funs, types), {"deploy_and_emit": 1})
        ep = res["deploy_and_emit"]
        self.assertEqual(ep["status"], "extracted")
        self.assertEqual(ep["issues"], [])
        effects = ep["paths"][0]["effects"]
        self.assertEqual([e["effect"] for e in effects], ["event", "token", "external_call"])
        self.assertEqual(effects[1]["method"], "try_decimals")
        self.assertEqual(effects[2]["function"], "deploy_contract")

    def test_missing_body_returns_unavailable(self):
        funs = [_fun(1, ["contract", "opaque_ep"], arg_count=1, statements=None)]
        res = llbc_effects.extract_llbc(self._base_llbc(funs), {"opaque_ep": 1})
        self.assertEqual(res["opaque_ep"]["status"], "unavailable")
        self.assertEqual(res["opaque_ep"]["issues"], ["missing function body"])

    def test_read_write_ty_and_map_read_let_lifting(self):
        types = [
            {"def_id": 400, "item_meta": {"name": [_ident("contract"), _ident("DataKey")]},
             "kind": {"Enum": [{"name": "Balances", "fields": []}]}},
            {"def_id": 401, "item_meta": {"name": [_ident("soroban_sdk"), _ident("storage"), _ident("Storage")]},
             "kind": {"Struct": []}},
            {"def_id": 402, "item_meta": {"name": [_ident("soroban_sdk"), _ident("storage"), _ident("Persistent")]},
             "kind": {"Struct": []}},
            {"def_id": 403, "item_meta": {"name": [_ident("soroban_sdk"), _ident("env"), _ident("Env")]},
             "kind": {"Struct": []}},
            {"def_id": 404, "item_meta": {"name": [_ident("soroban_sdk"), _ident("map"), _ident("Map")]},
             "kind": {"Struct": []}},
            {"def_id": 405, "item_meta": {"name": [_ident("soroban_sdk"), _ident("address"), _ident("Address")]},
             "kind": {"Struct": []}},
        ]
        def impl_fn(fid, ty_id, mod_parts, method):
            return _fun(fid, [], is_local=False, name_override=[
                *[_ident(p) for p in mod_parts], {"Impl": {"Ty": {"skip_binder": {"Adt": {"id": ty_id}}}}}, _ident(method)])
        map_ty = {"Adt": {"id": 404, "generics": {"types": [{"Adt": {"id": 405}}, {"Literal": {"Integer": "I128"}}]}}}
        key_ty = {"Adt": {"id": 400}}
        funs = [
            impl_fn(10, 403, ["soroban_sdk", "env"], "storage"),
            impl_fn(11, 401, ["soroban_sdk", "storage"], "persistent"),
            impl_fn(12, 402, ["soroban_sdk", "storage"], "get"),
            impl_fn(13, 402, ["soroban_sdk", "storage"], "set"),
            impl_fn(14, 404, ["soroban_sdk", "map"], "get"),
            impl_fn(15, 404, ["soroban_sdk", "map"], "set"),
            _fun(16, ["core", "option", "Option", "unwrap_or"], arg_count=2, is_local=False, statements=None),
            _fun(1, ["contract", "debit"], arg_count=3, statements=[
                _call_stmt(4, 10, [_copy(1)]),
                _call_stmt(5, 11, [_copy(4)]),
                _assign(6, {"Aggregate": [{"Adt": [{"id": 400}, 0, []]}, []]}),
                {"kind": {"Call": {"dest": _place(7), "call": {
                    "func": {"Regular": {"kind": {"Fun": 12}, "generics": {"types": [key_ty, map_ty]}}},
                    "args": [_copy(5), _copy(6)]}}}},
                _call_stmt(8, 14, [_copy(7), _copy(2)]),
                _call_stmt(9, 16, [_copy(8), _const_int(0)]),
                _assign(10, {"BinaryOp": [{"Sub": "Panic"}, _copy(9), _copy(3)]}),
                _assign(11, {"Ref": {"place": _place(7), "kind": "Mut"}}),
                _call_stmt(12, 15, [_copy(11), _copy(2), _copy(10)]),
                {"kind": {"Call": {"dest": _place(0), "call": {
                    "func": {"Regular": {"kind": {"Fun": 13}, "generics": {"types": [key_ty, map_ty]}}},
                    "args": [_copy(5), _copy(6), _copy(7)]}}}},
                _ret(),
            ]),
        ]
        for idx, nm in enumerate(("ret", "env", "from", "amount")):
            funs[-1]["body"]["Structured"]["locals"]["locals"][idx]["name"] = nm
        res = llbc_effects.extract_llbc(self._base_llbc(funs, types), {"debit": 1})
        ep = res["debit"]
        self.assertEqual(ep["status"], "extracted")
        effs = ep["paths"][0]["effects"]
        self.assertEqual(effs[0]["ty"], "Map<Address,i128>")
        self.assertEqual(effs[1]["ty"], "Map<Address,i128>")
        recs = llbc_effects.to_records(ep, ep["paths"][0])
        self.assertEqual([r.op for r in recs], ["get", "let", "map_set", "set"])
        self.assertEqual(recs[1].value, "r0.get(from).unwrap_or(0i128)")
        self.assertEqual(recs[2].value, "(v0-amount)")

    def test_token_call_with_comma_operand_falls_back_to_opaque(self):
        ep = {
            "paths": [{
                "index": 0,
                "conditions": [],
                "effects": [{
                    "effect": "token",
                    "method": "transfer",
                    "token": {"arg": "token"},
                    "args": [{"arg": "from"}, {"arg": "to"}, {"call": "fee", "args": [{"arg": "a"}, {"arg": "b"}]}],
                    "id": 0,
                }],
            }],
        }
        recs = llbc_effects.to_records(ep, ep["paths"][0])
        effect_records.validate([effect_records.to_dict(r) for r in recs])
        self.assertEqual(recs[0].op, "opaque")
        self.assertEqual(recs[0].kind, "external_call")

    def test_lazy_aeneas_retry_endpoints_filters_to_needed_only(self):
        import json
        from unittest import mock
        from srbl_core import helper_graph, scan as scan_mod

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            report_path = root / "report.json"
            scan_doc = {
                "workspace": str(root),
                "report": str(report_path),
                "counts": {"translated": 0, "translated_with_shim": 0, "translated_with_adapter": 0, "adapter_required": 2},
                "packages": {
                    "pkg": {
                        "lazy_aeneas": {"cargo_args": ["--package", "pkg"], "directory": str(root / "pkg")},
                        "attempts": [{"mode": "native", "status": "failed"}],
                        "endpoints": [
                            {"name": "needed_ep", "status": "adapter_required", "blockers": [{"stage": "aeneas"}],
                             "diagnostics": [], "evidence": []},
                            {"name": "unused_ep", "status": "adapter_required", "blockers": [{"stage": "aeneas"}],
                             "diagnostics": [], "evidence": []},
                        ],
                    }
                },
            }
            report_path.write_text(json.dumps(scan_doc))
            fake_inv = mock.MagicMock()
            fake_inv.functions.values.return_value = []
            seen_only = []

            def fake_retry(report, *args, only=None, **kwargs):
                seen_only.append(set(only))
                for r in report["endpoints"]:
                    if r["name"] in only:
                        r["status"] = "translated"

            with mock.patch.object(helper_graph, "_load", return_value=(fake_inv, "pin")), \
                 mock.patch.object(scan_mod, "scan_dispatched_roots", return_value=[]), \
                 mock.patch.object(scan_mod, "cargo_metadata", return_value={"packages": []}), \
                 mock.patch.object(scan_mod, "_retry_package_endpoints", side_effect=fake_retry):
                scan_mod.retry_endpoints(scan_doc, {"pkg::needed_ep"})

            self.assertEqual(seen_only, [{"needed_ep"}])
            self.assertEqual(scan_doc["counts"]["translated"], 1)
            self.assertEqual(scan_doc["counts"]["adapter_required"], 1)

    def test_unwind_map_and_struct_sets_through_unwrap(self):
        ep = {
            "paths": [{
                "index": 0,
                "conditions": [],
                "effects": [
                    {"effect": "read", "op": "get", "durability": "persistent",
                     "key": {"ctor": "contract::DataKey", "variant": "Balances", "fields": {}},
                     "id": 0, "ty": "Map<Address,i128>"},
                    {"effect": "write", "op": "set", "durability": "persistent",
                     "key": {"ctor": "contract::DataKey", "variant": "Balances", "fields": {}},
                     "value": {
                         "map_set": {"unwrap": {"read": 0}, "kind": "unwrap"},
                         "key": {"arg": "to"},
                         "value": {"op": "add", "args": [
                             {"unwrap": {"map_get": {"unwrap": {"read": 0}, "kind": "unwrap"}, "key": {"arg": "to"}},
                              "kind": "unwrap_or", "default": {"const": 0, "ty": "I128"}},
                             {"arg": "amount"},
                         ], "overflow": "panic"},
                     }, "ty": "Map<Address,i128>"},
                ],
            }],
        }
        recs = llbc_effects.to_records(ep, ep["paths"][0])
        effect_records.validate([effect_records.to_dict(r) for r in recs])
        self.assertEqual([r.op for r in recs], ["get", "let", "map_set", "set"])
        self.assertEqual(recs[1].value, "r0.get(to).unwrap_or(0i128)")
        self.assertEqual(recs[2].value, "(v0+amount)")

        ep_struct = {
            "paths": [{
                "index": 0,
                "conditions": [],
                "effects": [
                    {"effect": "read", "op": "get", "durability": "persistent",
                     "key": {"ctor": "contract::DataKey", "variant": "Market", "fields": {"0": {"arg": "asset"}}},
                     "id": 0, "ty": "Market"},
                    {"effect": "write", "op": "set", "durability": "persistent",
                     "key": {"ctor": "contract::DataKey", "variant": "Market", "fields": {"0": {"arg": "asset"}}},
                     "value": {
                         "with": {"unwrap": {"read": 0}, "kind": "unwrap"},
                         "field": "cash",
                         "value": {"op": "add", "args": [
                             {"field": "cash", "of": {"unwrap": {"read": 0}, "kind": "unwrap"}},
                             {"arg": "amount"},
                         ], "overflow": "checked"},
                     }, "ty": "Market"},
                ],
            }],
        }
        srecs = llbc_effects.to_records(ep_struct, ep_struct["paths"][0])
        effect_records.validate([effect_records.to_dict(r) for r in srecs])
        self.assertEqual([r.op for r in srecs], ["get", "field_set", "set"])
        self.assertEqual(srecs[1], effect_records.FieldSet(
            variable="r0", member="cash", value="r0.cash.checked_add(amount).unwrap()"))

    def test_analyze_zero_drafts_with_writes_is_no_supported_update(self):
        scan = {
            "status": "completed",
            "workspace": "/tmp",
            "packages": {
                "pkg": {
                    "status": "discovered",
                    "endpoints": [{"name": "initialize", "abi": {"name": "initialize", "inputs": [{"name": "admin", "type": "Address"}], "outputs": []}}],
                }
            },
        }
        ir = {
            "endpoints": {
                "pkg::initialize": {
                    "status": "extracted",
                    "issues": [],
                    "paths": [{
                        "index": 0,
                        "conditions": [],
                        "effects": [
                            {"effect": "auth", "address": {"arg": "admin"}, "args": []},
                            {"effect": "write", "op": "set", "durability": "instance",
                             "key": {"ctor": "pkg::DataKey", "variant": "Admin", "fields": {}},
                             "value": {"arg": "admin"}, "ty": "Address"},
                        ],
                    }],
                }
            }
        }
        rows, coverage = llbc_effects.analyze(scan, {}, {}, selected=["pkg::initialize"], ir=ir)
        self.assertEqual(rows, [])
        self.assertEqual(coverage["pkg::initialize"]["status"], "no_supported_update")

    def test_scalar_signed_integer_ty_str_and_record_members(self):
        types = [
            {"def_id": 1, "item_meta": {"name": [_ident("soroban_sdk"), _ident("address"), _ident("Address")]},
             "kind": {"Struct": []}},
            {"def_id": 2, "item_meta": {"name": [_ident("soroban_sdk"), _ident("map"), _ident("Map")]},
             "kind": {"Struct": []}},
            {"def_id": 3, "item_meta": {"name": [_ident("pkg"), _ident("Market")]},
             "kind": {"Struct": [{"name": "cash", "ty": {"Scalar": {"Integer": {"Signed": "I128"}}}}]}},
        ]
        prog = llbc_effects._Program(self._base_llbc([], types))
        map_ty = {"Adt": {"id": 2, "generics": {"types": [
            {"Adt": {"id": 1}}, {"Scalar": {"Integer": {"Signed": "I128"}}}]}}}
        self.assertEqual(prog.ty_str(map_ty), "Map<Address,i128>")
        self.assertEqual(prog.record_members(), {"Market.cash": "i128"})

    def test_analyze_normalizes_abi_address_and_drafts_map_and_struct_goals(self):
        scan = {
            "status": "completed",
            "workspace": "/tmp",
            "packages": {
                "pkg": {
                    "status": "discovered",
                    "endpoints": [
                        {"name": "rebalance", "abi": {"name": "rebalance", "inputs": [
                            {"name": "credit_to", "type": "address"}, {"name": "credit", "type": "i128"},
                            {"name": "debit_from", "type": "address"}, {"name": "debit", "type": "i128"},
                        ], "outputs": []}},
                        {"name": "deposit", "abi": {"name": "deposit", "inputs": [
                            {"name": "asset", "type": "address"}, {"name": "amount", "type": "i128"},
                        ], "outputs": []}},
                    ],
                }
            },
        }
        ir = {
            "endpoints": {
                "pkg::rebalance": {
                    "status": "extracted",
                    "issues": [],
                    "paths": [{
                        "index": 0,
                        "conditions": [],
                        "effects": [
                            {"effect": "read", "op": "get", "durability": "persistent",
                             "key": {"ctor": "pkg::DataKey", "variant": "Balances", "fields": {}},
                             "id": 0, "ty": "Map<Address,i128>"},
                            {"effect": "write", "op": "set", "durability": "persistent",
                             "key": {"ctor": "pkg::DataKey", "variant": "Balances", "fields": {}},
                             "value": {
                                 "map_set": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                 "key": {"arg": "credit_to"},
                                 "value": {"op": "add", "args": [
                                     {"unwrap": {"map_get": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                                 "key": {"arg": "credit_to"}},
                                      "kind": "unwrap_or", "default": {"const": 0, "ty": "I128"}},
                                     {"arg": "credit"},
                                 ], "overflow": "panic"},
                             }, "ty": "Map<Address,i128>"},
                        ],
                    }],
                },
                "pkg::deposit": {
                    "status": "extracted",
                    "issues": [],
                    "record_members": {"Market.cash": "i128"},
                    "paths": [{
                        "index": 0,
                        "conditions": [],
                        "effects": [
                            {"effect": "read", "op": "get", "durability": "persistent",
                             "key": {"ctor": "pkg::DataKey", "variant": "Market", "fields": {"0": {"arg": "asset"}}},
                             "id": 0, "ty": "Market"},
                            {"effect": "write", "op": "set", "durability": "persistent",
                             "key": {"ctor": "pkg::DataKey", "variant": "Market", "fields": {"0": {"arg": "asset"}}},
                             "value": {
                                 "with": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                 "field": "cash",
                                 "value": {"op": "add", "args": [
                                     {"field": "cash", "of": {"unwrap": {"read": 0}, "kind": "unwrap"}},
                                     {"arg": "amount"},
                                 ], "overflow": "checked"},
                             }, "ty": "Market"},
                        ],
                    }],
                },
            }
        }
        rows, coverage = llbc_effects.analyze(scan, {}, {}, selected=["pkg::rebalance", "pkg::deposit"], ir=ir)
        self.assertEqual(coverage["pkg::rebalance"]["status"], "drafted")
        self.assertEqual(coverage["pkg::deposit"]["status"], "drafted")
        ops = {(r["entrypoints"][0], r["predicate"]["operation"]) for r in rows}
        self.assertIn(("pkg::rebalance", "storage_frame"), ops)
        self.assertIn(("pkg::rebalance", "storage_reconciliation"), ops)
        self.assertIn(("pkg::deposit", "keyed_member_reconciliation"), ops)

    def test_map_drafts_for_and_field_rhs_lifting(self):
        from unittest import mock
        from srbl_core import map_drafts
        scan = {
            "status": "completed",
            "workspace": "/tmp",
            "packages": {
                "pkg": {
                    "status": "discovered",
                    "endpoints": [
                        {"name": "rebalance", "abi": {"name": "rebalance", "inputs": [
                            {"name": "credit_to", "type": "address"}, {"name": "credit", "type": "i128"},
                        ], "outputs": []}},
                        {"name": "withdraw", "abi": {"name": "withdraw", "inputs": [
                            {"name": "asset", "type": "address"}, {"name": "amount", "type": "i128"},
                        ], "outputs": []}},
                    ],
                }
            },
        }
        ir = {
            "endpoints": {
                "pkg::rebalance": {
                    "status": "extracted",
                    "issues": [],
                    "paths": [{
                        "index": 0,
                        "conditions": [],
                        "effects": [
                            {"effect": "read", "op": "get", "durability": "persistent",
                             "key": {"ctor": "pkg::DataKey", "variant": "Balances", "fields": {}},
                             "id": 0, "ty": "Map<Address,i128>"},
                            {"effect": "write", "op": "set", "durability": "persistent",
                             "key": {"ctor": "pkg::DataKey", "variant": "Balances", "fields": {}},
                             "value": {
                                 "map_set": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                 "key": {"arg": "credit_to"},
                                 "value": {"op": "add", "args": [
                                     {"unwrap": {"map_get": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                                 "key": {"arg": "credit_to"}},
                                      "kind": "unwrap_or", "default": {"const": 0, "ty": "I128"}},
                                     {"arg": "credit"},
                                 ], "overflow": "panic"},
                             }, "ty": "Map<Address,i128>"},
                        ],
                    }],
                },
                "pkg::withdraw": {
                    "status": "extracted",
                    "issues": [],
                    "record_members": {"Market.cash": "i128"},
                    "paths": [{
                        "index": 0,
                        "conditions": [],
                        "effects": [
                            {"effect": "read", "op": "get", "durability": "persistent",
                             "key": {"ctor": "pkg::DataKey", "variant": "Market", "fields": {"0": {"arg": "asset"}}},
                             "id": 0, "ty": "Market"},
                            {"effect": "write", "op": "set", "durability": "persistent",
                             "key": {"ctor": "pkg::DataKey", "variant": "Market", "fields": {"0": {"arg": "asset"}}},
                             "value": {
                                 "with": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                 "field": "cash",
                                 "value": {"op": "sub", "args": [
                                     {"field": "cash", "of": {"unwrap": {"read": 0}, "kind": "unwrap"}},
                                     {"op": "sub", "args": [
                                         {"arg": "amount"},
                                         {"op": "div", "args": [{"arg": "amount"}, {"const": 100, "ty": "I128"}]},
                                     ], "overflow": "checked"},
                                 ], "overflow": "checked"},
                             }, "ty": "Market"},
                        ],
                    }],
                },
            }
        }
        rows, coverage = llbc_effects.analyze(scan, {}, {}, selected=["pkg::rebalance", "pkg::withdraw"], ir=ir)
        self.assertEqual(coverage["pkg::withdraw"]["status"], "drafted")
        self.assertIn(("pkg::withdraw", "keyed_member_reconciliation"),
                      {(r["entrypoints"][0], r["predicate"]["operation"]) for r in rows})
        with mock.patch.object(llbc_effects, "extract", return_value=ir):
            paired = list(map_drafts.drafts_for(rows, {}, scan=scan))
        self.assertEqual(len(paired), 2)
        self.assertEqual(paired[0][3], "Balances")

    def test_checked_add_field_rhs_lifting(self):
        scan = {
            "status": "completed",
            "workspace": "/tmp",
            "packages": {
                "pkg": {
                    "status": "discovered",
                    "endpoints": [
                        {"name": "repay", "abi": {"name": "repay", "inputs": [
                            {"name": "asset", "type": "address"}, {"name": "amount", "type": "i128"},
                        ], "outputs": []}},
                    ],
                }
            },
        }
        ir = {
            "endpoints": {
                "pkg::repay": {
                    "status": "extracted",
                    "issues": [],
                    "record_members": {"Market.cash": "i128"},
                    "paths": [{
                        "index": 0,
                        "conditions": [],
                        "effects": [
                            {"effect": "read", "op": "get", "durability": "persistent",
                             "key": {"ctor": "pkg::DataKey", "variant": "Market", "fields": {"0": {"arg": "asset"}}},
                             "id": 0, "ty": "Market"},
                            {"effect": "write", "op": "set", "durability": "persistent",
                             "key": {"ctor": "pkg::DataKey", "variant": "Market", "fields": {"0": {"arg": "asset"}}},
                             "value": {
                                 "with": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                 "field": "cash",
                                 "value": {"unwrap": {
                                     "call": "core::num::{impl}::checked_add",
                                     "args": [
                                         {"field": "cash", "of": {"unwrap": {"read": 0}, "kind": "unwrap"}},
                                         {"unwrap": {"call": "core::num::{impl}::checked_sub", "args": [
                                             {"arg": "amount"},
                                             {"field": "1", "of": {"call": "pkg::resolve_repay", "args": [{"arg": "amount"}]}},
                                         ]}},
                                     ],
                                 }},
                             }, "ty": "Market"},
                        ],
                    }],
                },
            }
        }
        rows, coverage = llbc_effects.analyze(scan, {}, {}, selected=["pkg::repay"], ir=ir)
        self.assertEqual(coverage["pkg::repay"]["status"], "drafted")
        self.assertEqual(rows[0]["predicate"]["operation"], "keyed_member_reconciliation")
        self.assertEqual(rows[0]["predicate"]["collection"]["member"], "cash")

    def test_guard_conditions_emit_guard_opaque_records(self):
        ep = {
            "paths": [{
                "index": 0,
                "conditions": [
                    {"term": {"op": "gt", "args": [{"arg": "amount"}, {"const": 0, "ty": "I128"}]}, "not_in": [0]},
                    {"term": {"op": "le", "args": [{"arg": "amount"}, {"const": 100, "ty": "I128"}]}, "equals": 1},
                ],
                "effects": [],
            }],
        }
        recs = llbc_effects.to_records(ep, ep["paths"][0])
        effect_records.validate([effect_records.to_dict(r) for r in recs])
        self.assertEqual([r.kind for r in recs], ["guard", "guard"])
        self.assertEqual(recs[0].text, "assert!(amount>0i128)")
        self.assertEqual(recs[1].text, "assert!(amount<=100i128)")

    def test_stale_map_read_order_and_struct_map_entry_substitution(self):
        from srbl_core import map_drafts, state_candidates
        # 1. Stale read: both map_gets read m0 (depth 0), so both Lets precede both MapSets.
        ep_stale = {
            "paths": [{
                "index": 0,
                "conditions": [],
                "effects": [
                    {"effect": "read", "op": "get", "durability": "persistent",
                     "key": {"ctor": "pkg::DataKey", "variant": "Balances", "fields": {}},
                     "id": 0, "ty": "Map<Address,i128>"},
                    {"effect": "write", "op": "set", "durability": "persistent",
                     "key": {"ctor": "pkg::DataKey", "variant": "Balances", "fields": {}},
                     "value": {
                         "map_set": {
                             "map_set": {"unwrap": {"read": 0}, "kind": "unwrap"},
                             "key": {"arg": "credit_to"},
                             "value": {"op": "add", "args": [
                                 {"unwrap": {"map_get": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                             "key": {"arg": "credit_to"}},
                                  "kind": "unwrap_or", "default": {"const": 0, "ty": "I128"}},
                                 {"arg": "credit"},
                             ], "overflow": "panic"},
                         },
                         "key": {"arg": "debit_from"},
                         "value": {"op": "sub", "args": [
                             {"unwrap": {"map_get": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                         "key": {"arg": "debit_from"}},
                              "kind": "unwrap_or", "default": {"const": 0, "ty": "I128"}},
                             {"arg": "debit"},
                         ], "overflow": "panic"},
                     }, "ty": "Map<Address,i128>"},
                ],
            }],
        }
        recs = llbc_effects.to_records(ep_stale, ep_stale["paths"][0])
        self.assertEqual([r.op for r in recs], ["get", "let", "let", "map_set", "map_set", "set"])

        # 2. Struct map entry update: single .unwrap() in Let, entry0.balance in FieldSet, drafts member.
        scan = {
            "status": "completed",
            "workspace": "/tmp",
            "packages": {"pkg": {"status": "discovered", "endpoints": [
                {"name": "swap", "abi": {"name": "swap", "inputs": [
                    {"name": "token_in", "type": "address"}, {"name": "amount_in", "type": "i128"},
                ], "outputs": []}},
            ]}},
        }
        ir = {"endpoints": {"pkg::swap": {
            "status": "extracted",
            "issues": [],
            "record_members": {"Record.balance": "i128"},
            "paths": [{
                "index": 0,
                "conditions": [],
                "effects": [
                    {"effect": "read", "op": "get", "durability": "persistent",
                     "key": {"ctor": "pkg::DataKey", "variant": "Records", "fields": {}},
                     "id": 0, "ty": "Map<Address,Record>"},
                    {"effect": "write", "op": "set", "durability": "persistent",
                     "key": {"ctor": "pkg::DataKey", "variant": "Records", "fields": {}},
                     "value": {
                         "map_set": {"unwrap": {"read": 0}, "kind": "unwrap"},
                         "key": {"arg": "token_in"},
                         "value": {
                             "with": {"unwrap": {"map_get": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                                 "key": {"arg": "token_in"}}, "kind": "unwrap"},
                             "field": "balance",
                             "value": {"op": "add", "args": [
                                 {"field": "balance", "of": {"unwrap": {"map_get": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                                                        "key": {"arg": "token_in"}}, "kind": "unwrap"}},
                                 {"arg": "amount_in"},
                             ], "overflow": "panic"},
                         },
                     }, "ty": "Map<Address,Record>"},
                ],
            }],
        }}}
        rows, coverage = llbc_effects.analyze(scan, {}, {}, selected=["pkg::swap"], ir=ir)
        self.assertEqual(coverage["pkg::swap"]["status"], "drafted")
        self.assertTrue(any(r["predicate"]["collection"].get("member") == "balance" for r in rows))

    def test_struct_map_entry_lifts_computed_rhs_for_member_goals(self):
        from srbl_core import map_drafts
        scan = {
            "status": "completed",
            "workspace": "/tmp",
            "packages": {"pkg": {"status": "discovered", "endpoints": [
                {"name": "swap", "abi": {"name": "swap", "inputs": [
                    {"name": "token_in", "type": "address"}, {"name": "amount_in", "type": "i128"},
                    {"name": "token_out", "type": "address"},
                ], "outputs": []}},
            ]}},
        }
        ir = {"endpoints": {"pkg::swap": {
            "status": "extracted",
            "issues": [],
            "record_members": {"Record.balance": "i128"},
            "paths": [{
                "index": 0,
                "conditions": [],
                "effects": [
                    {"effect": "read", "op": "get", "durability": "persistent",
                     "key": {"ctor": "pkg::DataKey", "variant": "Records", "fields": {}},
                     "id": 0, "ty": "Map<Address,Record>"},
                    {"effect": "write", "op": "set", "durability": "persistent",
                     "key": {"ctor": "pkg::DataKey", "variant": "Records", "fields": {}},
                     "value": {
                         "map_set": {
                             "map_set": {"unwrap": {"read": 0}, "kind": "unwrap"},
                             "key": {"arg": "token_in"},
                             "value": {
                                 "with": {"unwrap": {"map_get": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                                     "key": {"arg": "token_in"}}, "kind": "unwrap"},
                                 "field": "balance",
                                 "value": {"op": "add", "args": [
                                     {"field": "balance", "of": {"unwrap": {"map_get": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                                                            "key": {"arg": "token_in"}}, "kind": "unwrap"}},
                                     {"arg": "amount_in"},
                                 ], "overflow": "panic"},
                             },
                         },
                         "key": {"arg": "token_out"},
                         "value": {
                             "with": {"unwrap": {"map_get": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                                 "key": {"arg": "token_out"}}, "kind": "unwrap"},
                             "field": "balance",
                             "value": {"op": "sub", "args": [
                                 {"field": "balance", "of": {"unwrap": {"map_get": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                                                        "key": {"arg": "token_out"}}, "kind": "unwrap"}},
                                 {"call": "pkg::quote_out", "args": [{"arg": "amount_in"}]},
                             ], "overflow": "panic"},
                         },
                     }, "ty": "Map<Address,Record>"},
                ],
            }],
        }}}
        rows, coverage = llbc_effects.analyze(scan, {}, {}, selected=["pkg::swap"], ir=ir)
        self.assertEqual(coverage["pkg::swap"]["status"], "drafted")
        ops = {(r["predicate"]["operation"], r["predicate"]["collection"].get("member")) for r in rows}
        self.assertIn(("storage_frame", "balance"), ops)
        self.assertIn(("storage_reconciliation", "balance"), ops)
        ep = ir["endpoints"]["pkg::swap"]
        row, fields = llbc_effects._endpoint_context(
            scan["packages"]["pkg"]["endpoints"][0]["abi"], ep, ep["paths"][0],
            llbc_effects.to_records(ep, ep["paths"][0]))
        prog = map_drafts.program(row, fields, "Records", "balance")
        self.assertTrue(prog["opaque"])

    def test_bool_switch_case_lifted_guard_and_predicate_dedup(self):
        # 1. Bare {"Bool": False} in Switch branch case becomes 0 (not JSON string)
        funs = [
            _fun(1, ["contract", "guarded"], arg_count=1, statements=[
                {"kind": {"Switch": {
                    "data": {"scrutinee": {"Value": _copy(1)}, "branches": [[[{"Bool": False}, {"Deduplicated": 0}], 0]], "fallback": 1},
                    "branches": [
                        {"statements": [{"kind": "Panic"}]},
                        {"statements": [_assign(0, _const_int(1)), _ret()]},
                    ],
                }}},
            ]),
        ]
        res = llbc_effects.extract_llbc(self._base_llbc(funs), {"guarded": 1})
        self.assertEqual(res["guarded"]["paths"][0]["conditions"], [{"term": {"arg": "arg1"}, "not_in": [0]}])

        # 2. Multi-path endpoint with identical predicate deduplicates to 1 row,
        #    and lifted call term in condition becomes assert!(v0>0i128).
        scan = {
            "status": "completed",
            "workspace": "/tmp",
            "packages": {"pkg": {"status": "discovered", "endpoints": [
                {"name": "swap", "abi": {"name": "swap", "inputs": [
                    {"name": "token_in", "type": "address"}, {"name": "amount_out", "type": "i128"},
                ], "outputs": []}},
            ]}},
        }
        quote_call = {"call": "pkg::quote_in", "args": [
            {"field": "weight", "of": {"unwrap": {"map_get": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                                  "key": {"arg": "token_in"}}, "kind": "unwrap"}},
            {"arg": "amount_out"},
        ]}
        effects = [
            {"effect": "read", "op": "get", "durability": "persistent",
             "key": {"ctor": "pkg::DataKey", "variant": "Records", "fields": {}},
             "id": 0, "ty": "Map<Address,Record>"},
            {"effect": "write", "op": "set", "durability": "persistent",
             "key": {"ctor": "pkg::DataKey", "variant": "Records", "fields": {}},
             "value": {
                 "map_set": {"unwrap": {"read": 0}, "kind": "unwrap"},
                 "key": {"arg": "token_in"},
                 "value": {
                     "with": {"unwrap": {"map_get": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                         "key": {"arg": "token_in"}}, "kind": "unwrap"},
                     "field": "balance",
                     "value": {"op": "add", "args": [
                         {"field": "balance", "of": {"unwrap": {"map_get": {"unwrap": {"read": 0}, "kind": "unwrap"},
                                                                "key": {"arg": "token_in"}}, "kind": "unwrap"}},
                         quote_call,
                     ], "overflow": "panic"},
                 },
             }, "ty": "Map<Address,Record>"},
        ]
        conds = [{"term": {"op": "gt", "args": [quote_call, {"const": 0, "ty": "I128"}]}, "not_in": [0]}]
        conds2 = [{"term": {"op": "gt", "args": [quote_call, {"const": 1, "ty": "I128"}]}, "not_in": [0]}]
        ir = {"endpoints": {"pkg::swap": {
            "status": "extracted",
            "issues": [],
            "record_members": {"Record.balance": "i128"},
            "paths": [
                {"index": 0, "conditions": conds, "effects": effects},
                {"index": 1, "conditions": conds, "effects": effects},
            ],
        }}}
        rows, _ = llbc_effects.analyze(scan, {}, {}, selected=["pkg::swap"], ir=ir)
        recons = [r for r in rows if r["predicate"]["operation"] == "storage_reconciliation"]
        self.assertEqual(len(recons), 1)
        # Same predicate with different guards/recs must preserve both rows.
        ir_diff = {"endpoints": {"pkg::swap": {
            "status": "extracted",
            "issues": [],
            "record_members": {"Record.balance": "i128"},
            "paths": [
                {"index": 0, "conditions": conds, "effects": effects},
                {"index": 1, "conditions": conds2, "effects": effects},
            ],
        }}}
        rows_diff, _ = llbc_effects.analyze(scan, {}, {}, selected=["pkg::swap"], ir=ir_diff)
        recons_diff = [r for r in rows_diff if r["predicate"]["operation"] == "storage_reconciliation"]
        self.assertEqual(len(recons_diff), 2)
        recs = llbc_effects.to_records(ir["endpoints"]["pkg::swap"], ir["endpoints"]["pkg::swap"]["paths"][0])
        guard_texts = [r.text for r in recs if r.op == "opaque" and r.kind == "guard"]
        self.assertIn("assert!(v1>0i128)", guard_texts)

    def test_to_records_renders_loop_effect_as_parseable_call_opaque(self):
        ep_row = {"params": ["env"], "effects": []}
        path = {
            "index": 0,
            "conditions": [],
            "effects": [{"effect": "loop", "loop_id": "items_0", "summary": {"per_item_paths": []}}],
        }
        recs = llbc_effects.to_records(ep_row, path)
        self.assertEqual(len(recs), 1)
        self.assertEqual(recs[0].op, "opaque")
        self.assertEqual(recs[0].kind, "call")
        self.assertEqual(recs[0].text, "for_each(items_0)")
        reparsed = [effect_records.parse(effect_records.to_dict(r)) for r in recs]
        self.assertEqual(reparsed, recs)

    def test_freeze_deterministic_across_insertion_order_over_budget(self):
        # >4096 nodes with identical keys/values in opposite insertion order must freeze identically.
        d1 = {f"k{i:04d}": {"nested": [i, i + 1]} for i in range(1500)}
        d2 = {f"k{i:04d}": {"nested": [i, i + 1]} for i in reversed(range(1500))}
        self.assertEqual(llbc_effects._freeze(d1), llbc_effects._freeze(d2))

    def test_extract_sub_extraction_fallback_and_to_records_resilience(self):
        import json
        from unittest.mock import patch
        from srbl_core import diverging_calls, helper_graph
        from srbl_core.execution import CheckError

        # 1. Scalar and None-conditions paths degrade cleanly without raising TypeError.
        self.assertEqual(llbc_effects.to_records({}, 42), [])
        self.assertEqual(llbc_effects.to_records({}, {"effects": [], "conditions": None}), [])

        # 2. extract() falls back to _candidate_llbc_paths only when diverging_calls.recorded succeeds.
        with tempfile.TemporaryDirectory() as td:
            pkg_dir = Path(td)
            wasm = pkg_dir / "pkg.wasm"
            wasm.write_bytes(b"")
            bad_sub = pkg_dir / "endpoint-0" / "contract.llbc"
            good_sub = pkg_dir / "endpoint-1" / "contract.llbc"
            bad_sub.parent.mkdir()
            good_sub.parent.mkdir()

            base_llbc = self._base_llbc([
                _fun(1, ["pkg", "__ep", "deposit"], statements=[_call_stmt(0, 2, [_copy(1)])]),
                _fun(2, ["pkg", "deposit"], statements=None),
            ])
            sub_llbc = {
                "translated": self._base_llbc([
                    _fun(1, ["pkg", "__ep", "deposit"], statements=[_call_stmt(0, 2, [_copy(1)])]),
                    _fun(2, ["pkg", "deposit"], statements=[_assign(0, _const_int(7)), _ret()]),
                ])
            }
            bad_sub.write_text(json.dumps(sub_llbc))
            good_sub.write_text(json.dumps(sub_llbc))

            scan = {
                "packages": {
                    "pkg": {
                        "wasm": {"path": str(wasm)},
                        "endpoints": [{"name": "deposit"}],
                        "attempts": [],
                    }
                }
            }
            base_inv = helper_graph._Inventory(base_llbc)

            def fake_recorded(path):
                if Path(path).resolve() == bad_sub.resolve():
                    raise CheckError("unrecorded rewrite")
                return {}

            with patch.object(helper_graph, "_load", return_value=(base_inv, "basepin")), \
                 patch.object(diverging_calls, "recorded", side_effect=fake_recorded):
                res = llbc_effects.extract(scan)
            ep_row = res["endpoints"]["pkg::deposit"]
            self.assertEqual(ep_row["status"], "extracted")
            self.assertEqual(Path(ep_row["llbc_source"]).resolve(), good_sub.resolve())


if __name__ == "__main__":
    unittest.main()
