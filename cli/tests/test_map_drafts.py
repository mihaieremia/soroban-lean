"""Inferred map drafts are settled only by a checked Lean proof or a checked counterexample."""
import copy
from hashlib import sha256
from pathlib import Path
import re
import shutil
import tempfile
import unittest

from unittest.mock import patch

from srbl_core import llbc_effects, map_drafts, source_resolution, storage_effects
from srbl_core.evidence import fingerprint

ROOT = Path(__file__).resolve().parents[2]
HEADER = """#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, Address, Env, Map};
#[contracttype]
enum DataKey { Reserves }
#[contract]
pub struct Pool;
#[contractimpl]
impl Pool {
    pub fn swap(env: Env, token_in: Address, amount_in: i128, token_out: Address, amount_out: i128) {
        let store = env.storage().persistent();
        let mut reserves: Map<Address, i128> = store.get(&DataKey::Reserves).unwrap();
"""
# Reads both balances before either write: a same-token swap loses amount_in.
BUGGY = HEADER + """        let bal_in = reserves.get(token_in.clone()).unwrap_or(0);
        let bal_out = reserves.get(token_out.clone()).unwrap_or(0);
        reserves.set(token_in, bal_in + amount_in);
        reserves.set(token_out, bal_out - amount_out);
        store.set(&DataKey::Reserves, &reserves);
    }
}
"""
FIXED = HEADER + """        let bal_in = reserves.get(token_in.clone()).unwrap_or(0);
        reserves.set(token_in, bal_in + amount_in);
        let bal_out = reserves.get(token_out.clone()).unwrap_or(0);
        reserves.set(token_out, bal_out - amount_out);
        store.set(&DataKey::Reserves, &reserves);
    }
}
"""

HIDDEN_WRITE = """#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, storage::Persistent, Address, Env, Map};
#[contracttype]
enum DataKey { Reserves }

fn hidden(store: &Persistent, who: &Address, amount: i128) {
    let mut reserves: Map<Address, i128> = store.get(&DataKey::Reserves).unwrap();
    let prior = reserves.get(who.clone()).unwrap_or(0);
    reserves.set(who.clone(), prior + amount);
    store.set(&DataKey::Reserves, &reserves);
}

#[contract]
pub struct Pool;
#[contractimpl]
impl Pool {
    pub fn swap(env: Env, token_in: Address, amount_in: i128, token_out: Address, amount_out: i128) {
        let store = env.storage().persistent();
        hidden(&store, &token_in, amount_in);
        let mut reserves: Map<Address, i128> = store.get(&DataKey::Reserves).unwrap();
        let bal_in = reserves.get(token_in.clone()).unwrap_or(0);
        reserves.set(token_in, bal_in + amount_in);
        store.set(&DataKey::Reserves, &reserves);
    }
}
"""


def _swap_ir(text):
    key = {"ctor": "DataKey", "variant": "Reserves", "fields": {}}
    read0 = {"effect": "read", "id": 0, "op": "get", "durability": "persistent", "key": key, "ty": "Map<Address,i128>"}
    m0 = {"read": 0}
    get_in = {"unwrap": {"map_get": m0, "key": {"arg": "token_in"}}, "kind": "unwrap_or", "default": {"const": 0, "ty": "i128"}}
    set_in = {"map_set": m0, "key": {"arg": "token_in"},
              "value": {"op": "add", "args": [get_in, {"arg": "amount_in"}]}}
    stale = "let bal_out = reserves.get(token_out.clone()).unwrap_or(0);" in text and \
        text.index("reserves.get(token_out") < text.index("reserves.set(token_in")
    out_map = m0 if stale else set_in
    get_out = {"unwrap": {"map_get": out_map, "key": {"arg": "token_out"}}, "kind": "unwrap_or", "default": {"const": 0, "ty": "i128"}}
    op_out = "add" if "bal_out + amount_out" in text else "sub"
    if "reserves.set(token_out" in text:
        final_map = {"map_set": set_in, "key": {"arg": "token_out"},
                     "value": {"op": op_out, "args": [get_out, {"arg": "amount_out"}]}}
    else:
        final_map = set_in
    write1 = {"effect": "write", "id": 1, "op": "set", "durability": "persistent",
              "key": key, "value": final_map, "ty": "Map<Address,i128>"}
    ep = {"root": {"def_id": 0, "llbc_path": "p::swap"},
          "params": ["e", "token_in", "amount_in", "token_out", "amount_out"],
          "status": "extracted", "issues": [], "panicking_paths": 0,
          "paths": [{"index": 0, "outcome": "ok", "conditions": [], "effects": [read0, write1]}]}
    return {"format": llbc_effects.FORMAT, "endpoints": {"p::swap": ep}}


def drafts(text):
    row = storage_effects.extract(text, ["swap"], address_keys=True)["endpoints"]["swap"]
    args = [dict(name=k, type=v.lower()) for k, v in row["inputs"].items()]
    ep = dict(name="swap", abi=dict(name="swap", inputs=args, outputs=[]))
    package = dict(status="discovered", endpoints=[ep], project=dict(source="lib.rs"))
    root = tempfile.mkdtemp()
    Path(root, "lib.rs").write_text(text)
    scan = dict(workspace=root, status="completed", packages=dict(p=package))
    resolved = source_resolution.resolve(scan)
    ir = _swap_ir(text)
    rows, _ = llbc_effects.analyze(scan, resolved, {"p::swap": dict(status="complete", sha256="d" * 64)}, ir=ir)
    return {r["predicate"]["operation"]: r for r in rows}, resolved, scan, ir


def search(text, operation):
    rows, resolved, scan, ir = drafts(text)
    try:
        with patch.object(llbc_effects, "extract", return_value=ir):
            (row, method, fields, field), = [d for d in map_drafts.drafts_for([rows[operation]], resolved, scan=scan)]
        prog = map_drafts.program(method, fields, field)
        return map_drafts.counterexample(prog, row["predicate"]), prog
    finally:
        shutil.rmtree(scan["workspace"], ignore_errors=True)


class MapDrafts(unittest.TestCase):

    def test_aliasing_search(self):
        witness, _ = search(BUGGY, "storage_reconciliation")
        self.assertEqual(witness["aliases"], [["token_in", "token_out"]])
        args = witness["arguments"]
        self.assertEqual(args["token_in"], args["token_out"])
        self.assertEqual(witness["key"], args["token_in"])
        for text in (BUGGY, FIXED):
            self.assertIsNone(search(text, "storage_frame")[0])
        self.assertIsNone(search(FIXED, "storage_reconciliation")[0])

    def test_changed_draft_is_refuted(self):
        rows, _, scan, _ = drafts(FIXED)
        shutil.rmtree(scan["workspace"], ignore_errors=True)
        row = copy.deepcopy(rows["storage_reconciliation"])
        row["predicate"]["observations"][1]["sign"] = 1
        _, prog = search(FIXED, "storage_reconciliation")
        self.assertIsNotNone(map_drafts.counterexample(prog, row["predicate"]))

    def test_out_of_subset_is_unsupported(self):
        rows, resolved, scan, ir = drafts(FIXED)
        try:
            with patch.object(llbc_effects, "extract", return_value=ir):
                (_, method, fields, field), = map_drafts.drafts_for([rows["storage_reconciliation"]], resolved, scan=scan)
        finally:
            shutil.rmtree(scan["workspace"], ignore_errors=True)
        changed = dict(method, effects=method["effects"] + [dict(op="set", field="other", value="x")])
        with self.assertRaises(map_drafts.Unsupported):
            map_drafts.program(changed, fields, field)
        with self.assertRaises(map_drafts.Unsupported):
            map_drafts._expr("a * b", {"a", "b"})
        self.assertEqual(map_drafts._expr("a.checked_add(b).unwrap() - 2i128", {"a", "b"}),
                         ("sub", ("add", ("var", "a"), ("var", "b")), ("lit", 2)))

    @unittest.skipUnless(shutil.which("lake"), "requires the pinned Lean toolchain")
    def test_lean_settles_buggy_and_fixed(self):
        verdicts = {}
        witnesses = {}
        for label, text in (("buggy", BUGGY), ("fixed", FIXED)):
            rows, resolved, scan, ir = drafts(text)
            items = list(rows.values())
            try:
                with tempfile.TemporaryDirectory() as out, patch.object(llbc_effects, "extract", return_value=ir):
                    map_drafts.discharge(items, resolved, Path(out), ROOT, scan=scan)
                    for row in items:
                        self.assertEqual(row["sha256"], fingerprint({k: v for k, v in row.items() if k != "sha256"}))
                        verdicts[label, row["predicate"]["operation"]] = row["status"]
                        if "unchecked_counterexample" in row:
                            witnesses[label, row["predicate"]["operation"]] = row["unchecked_counterexample"]
                        if row["status"] != "open":
                            want_replay = "shadow_only" if row["status"] == "ungrounded_shadow_blocked" else "passed"
                            self.assertEqual(row["replay"], want_replay)
                            self.assertTrue(Path(out, row["model_report"]).is_file())
            finally:
                shutil.rmtree(scan["workspace"], ignore_errors=True)
        # Non-refuted IR-extracted drafts settle to checked_under_model; without confirmed
        # native witness_replay, buggy counterexample stays fail-closed open with witness recorded.
        self.assertEqual(verdicts, {
            ("buggy", "storage_frame"): "checked_under_model",
            ("buggy", "storage_reconciliation"): "open",
            ("fixed", "storage_frame"): "checked_under_model",
            ("fixed", "storage_reconciliation"): "checked_under_model"})
        self.assertIn(("buggy", "storage_reconciliation"), witnesses)


if __name__ == "__main__":
    unittest.main()
