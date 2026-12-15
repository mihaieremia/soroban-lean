"""Struct-valued map entries behind storage helpers, with opaque computed deltas."""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import effect_records, llbc_effects, map_drafts, source_resolution, state_candidates, storage_effects
from srbl_core.evidence import fingerprint
from srbl_core.infer import _tokens

ROOT = Path(__file__).resolve().parents[2]
HELPERS = """#![no_std]
use soroban_sdk::{
    assert_with_error, contract, contracterror, contractimpl, contracttype, panic_with_error, token,
    unwrap::UnwrapOptimized, Address, Env, Map,
};

#[contracttype]
#[derive(Clone)]
pub struct Record {
    pub balance: i128,
    pub weight: i128,
}

#[contracttype]
pub enum DataKey {
    Records,
    Fee,
}

#[contracterror]
#[derive(Copy, Clone)]
pub enum Error {
    Missing = 1,
    Limit = 2,
}

pub fn read_records(e: &Env) -> Map<Address, Record> {
    let key = DataKey::Records;
    e.storage().persistent().extend_ttl(&key, 100, 200);
    e.storage()
        .persistent()
        .get::<DataKey, Map<Address, Record>>(&key)
        .unwrap_optimized()
}

pub fn write_records(e: &Env, records: Map<Address, Record>) {
    let key = DataKey::Records;
    e.storage().persistent().set(&key, &records);
    e.storage().persistent().extend_ttl(&key, 100, 200);
}

pub fn read_fee(e: &Env) -> i128 {
    let key = DataKey::Fee;
    e.storage().instance().get::<DataKey, i128>(&key).unwrap_or(0)
}

pub fn quote(in_rec: &Record, out_rec: &Record, amount_in: i128, fee: i128) -> i128 {
    let scaled = amount_in * (10_000 - fee) / 10_000;
    out_rec.balance * scaled / (in_rec.balance + scaled)
}

pub fn pull(e: &Env, token: &Address, from: &Address, amount: i128) {
    token::Client::new(e, token).transfer(from, &e.current_contract_address(), &amount);
}

pub fn push(e: &Env, token: &Address, to: &Address, amount: i128) {
    token::Client::new(e, token).transfer(&e.current_contract_address(), to, &amount);
}

#[contract]
pub struct Pool;

#[contractimpl]
impl Pool {
    pub fn trade(e: Env, token_in: Address, amount_in: i128, token_out: Address, user: Address) -> i128 {
        user.require_auth();
        e.storage().instance().extend_ttl(100, 200);
        execute_trade(e, token_in, amount_in, token_out, user)
    }
}
"""
PROLOGUE = """
pub fn execute_trade(e: Env, token_in: Address, amount_in: i128, token_out: Address, user: Address) -> i128 {
    assert_with_error!(&e, amount_in > 0, Error::Limit);
    let fee = read_fee(&e);
    let mut records = read_records(&e);
    let mut in_rec = records
        .get(token_in.clone())
        .unwrap_or_else(|| panic_with_error!(&e, Error::Missing));
    let mut out_rec = records
        .get(token_out.clone())
        .unwrap_or_else(|| panic_with_error!(&e, Error::Missing));
    let amount_out = quote(&in_rec, &out_rec, amount_in, fee);
    in_rec.balance = in_rec.balance.checked_add(amount_in).unwrap_optimized();
    assert_with_error!(&e, out_rec.balance >= amount_out, Error::Limit);
"""
EPILOGUE = """    write_records(&e, records);
    amount_out
}
"""
# Both records are read before either write: equal tokens lose amount_in.
BUGGY = HELPERS + PROLOGUE + """    out_rec.balance = out_rec.balance - amount_out;
    pull(&e, &token_in, &user, amount_in);
    push(&e, &token_out, &user, amount_out);
    records.set(token_in, in_rec);
    records.set(token_out, out_rec);
""" + EPILOGUE
# The map is read again after the token calls, yet the records are stale.
STALE = HELPERS + PROLOGUE + """    out_rec.balance = out_rec.balance - amount_out;
    pull(&e, &token_in, &user, amount_in);
    push(&e, &token_out, &user, amount_out);
    let mut records = read_records(&e);
    records.set(token_in, in_rec);
    records.set(token_out, out_rec);
""" + EPILOGUE
# Written in the other order, equal tokens lose the computed amount_out instead.
REORDERED = BUGGY.replace("""    records.set(token_in, in_rec);
    records.set(token_out, out_rec);
""", """    records.set(token_out, out_rec);
    records.set(token_in, in_rec);
""")
# The same conditional aliasing witness, but the opaque producer can only
# return the one value excluded by that witness.
ZERO_REORDERED = REORDERED.replace("""    let scaled = amount_in * (10_000 - fee) / 10_000;
    out_rec.balance * scaled / (in_rec.balance + scaled)
""", """    0
""")
# The second record is read again after the first write.
FIXED = HELPERS + PROLOGUE + """    pull(&e, &token_in, &user, amount_in);
    push(&e, &token_out, &user, amount_out);
    records.set(token_in, in_rec);
    let mut out_rec = records
        .get(token_out.clone())
        .unwrap_or_else(|| panic_with_error!(&e, Error::Missing));
    out_rec.balance = out_rec.balance - amount_out;
    records.set(token_out, out_rec);
""" + EPILOGUE


CLIENTS = {"token::Client": "soroban_sdk::token::{soroban_sdk::token::TokenClient}",
           "token::StellarAssetClient": "soroban_sdk::token::{soroban_sdk::token::StellarAssetClient}",
           "vault::Client": "p::vault::{p::vault::Client}"}


def call_sites(source, first):
    """Charon-style per-site callees of single-line client calls: impl self type included."""
    sites = []
    for offset, text in enumerate(source.split("\n")):
        for match in re.finditer(r"((?:token|vault)::(?:StellarAsset)?Client)::new\([^)]*\)\.(\w+)\(", text):
            impl = CLIENTS[match[1]]
            for method in ("new", match[2]):
                sites.append(dict(line=first + offset, end_line=first + offset, callee=f"{impl}::{method}"))
    return sites


def closure(text, root="p::trade"):
    """A complete synthetic helper closure, as the Charon inventory reports it."""
    tokens = list(_tokens(text))
    names = [tokens[i + 1] for i, t in enumerate(tokens) if t == "fn" and tokens[i - 1] == "pub"]
    bodies = {}
    for name in names:
        match = re.search(r"pub fn " + name + r"\(", text)
        start, depth = text.index("{", match.end()), 0
        for i in range(start, len(text)):
            depth += {"{": 1, "}": -1}.get(text[i], 0)
            if not depth:
                bodies[name] = (match.start(), text[match.start():i + 1])
                break
    calls = {name: {other for other in names if other != name and re.search(r"\b" + other + r"\(", body)}
             for name, (_, body) in bodies.items()}
    helpers, pending, callers = [], [root.split("::")[-1]], {}
    while pending:
        current = pending.pop()
        for callee in sorted(calls[current]):
            callers.setdefault(callee, set()).add("p::" + current)
            if callee not in callers or len(callers[callee]) == 1:
                pending.append(callee)
    for name in sorted(callers):
        pos, source = bodies[name]
        line = text.count("\n", 0, pos) + 1
        helpers.append(dict(path="p::" + name, source=source, sha256=sha256(source.encode()).hexdigest(),
                            called_by=sorted(callers[name]), file="lib.rs", line=line,
                            citation=f"lib.rs#L{line}", call_sites=call_sites(source, line)))
    # Charon resolves token-client methods to their interface paths.
    external = sorted({"soroban_sdk::token::" + m for m in re.findall(r"Client::new\(e, token\)\.(\w+)", text)}
                      | ({"soroban_sdk::token::new"} if "Client::new" in text else set()))
    return dict(status="complete", root=dict(path=root), helpers=helpers, external=external, sha256="c" * 64)


def wasm(*exports):
    """A minimal Wasm module whose export section names these functions."""
    body = bytes([len(exports)]) + b"".join(bytes([len(n)]) + n.encode() + b"\0\0" for n in exports)
    return b"\0asm\x01\0\0\0" + bytes([7, len(body)]) + body


def _trade_ir(text):
    fee_key = {"ctor": "DataKey", "variant": "Fee", "fields": {}}
    rec_key = {"ctor": "DataKey", "variant": "Records", "fields": {}}
    read0 = {"effect": "read", "id": 0, "op": "get", "durability": "instance", "key": fee_key, "ty": "i128"}
    read1 = {"effect": "read", "id": 1, "op": "get", "durability": "persistent", "key": rec_key, "ty": "Map<Address,Record>"}
    m1 = {"read": 1}
    in_rec = {"unwrap": {"map_get": m1, "key": {"arg": "token_in"}}, "kind": "unwrap"}
    stale = "let mut out_rec = records\n        .get(token_out.clone())" not in text.split("records.set(token_in", 1)[-1]
    in_rec_new = {"with": in_rec, "field": "balance",
                  "value": {"op": "add", "args": [{"field": "balance", "of": in_rec}, {"arg": "amount_in"}]}}
    set_in_first = {"map_set": m1, "key": {"arg": "token_in"}, "value": in_rec_new}
    out_map = m1 if stale else set_in_first
    out_rec = {"unwrap": {"map_get": out_map, "key": {"arg": "token_out"}}, "kind": "unwrap"}
    quote_val = {"arg": "amount_out"}
    out_rec_new = {"with": out_rec, "field": "balance",
                   "value": {"op": "sub", "args": [{"field": "balance", "of": out_rec}, quote_val]}}
    reordered = text.find("records.set(token_out") < text.find("records.set(token_in")
    if reordered:
        set_out = {"map_set": m1, "key": {"arg": "token_out"}, "value": out_rec_new}
        final_map = {"map_set": set_out, "key": {"arg": "token_in"}, "value": in_rec_new}
    else:
        final_map = {"map_set": set_in_first, "key": {"arg": "token_out"}, "value": out_rec_new}
    write2 = {"effect": "write", "id": 2, "op": "set", "durability": "persistent",
              "key": rec_key, "value": final_map, "ty": "Map<Address,Record>"}
    auth = {"effect": "auth", "address": {"arg": "user"}}
    ttl = {"effect": "ttl", "durability": "instance", "threshold": {"const": 100}, "extend_to": {"const": 200}}
    effects = [auth, ttl, read0, read1]
    if "burn_fee(" in text:
        effects.append({"effect": "token", "token": {"arg": "token_in"}, "method": "burn",
                        "args": [{"current_contract": True}, {"arg": "amount_in"}]})
    elif "sweep(" in text:
        effects.append({"effect": "external_call", "contract": {"arg": "token_in"}, "function": "transfer",
                        "args": [{"arg": "user"}, {"current_contract": True}, {"arg": "amount_in"}]})
    else:
        effects.append({"effect": "token", "token": {"arg": "token_in"}, "method": "transfer",
                        "args": [{"arg": "user"}, {"current_contract": True}, {"arg": "amount_in"}]})
    effects.append({"effect": "token", "token": {"arg": "token_out"}, "method": "transfer",
                    "args": [{"current_contract": True}, {"arg": "user"}, quote_val]})
    effects.append(write2)
    ep = {"root": {"def_id": 0, "llbc_path": "p::trade"},
          "params": ["e", "token_in", "amount_in", "token_out", "user"],
          "status": "extracted", "issues": [], "panicking_paths": 0,
          "record_members": {"Record.balance": "i128"},
          "paths": [{"index": 0, "outcome": "ok", "conditions": [], "effects": effects}]}
    return {"format": llbc_effects.FORMAT, "endpoints": {"p::trade": ep}}


def _to_records_with_quote(text):
    orig = llbc_effects.to_records
    qtext = "0" if "    0\n" in text else "quote(&in_rec, &out_rec, amount_in, fee)"

    def wrapped(ep_row, path):
        recs = orig(ep_row, path)
        return [effect_records.Opaque(kind="value", text=qtext, bind="amount_out")] + recs

    return wrapped


_LAST_SCAN = None
_LAST_IR = None


def drafts_with(text, graph, exports=("trade",)):
    global _LAST_SCAN, _LAST_IR
    ep = dict(name="trade", abi=dict(name="trade", outputs=["i128"], inputs=[
        dict(name="token_in", type="address"), dict(name="amount_in", type="i128"),
        dict(name="token_out", type="address"), dict(name="user", type="address")]))
    package = dict(status="discovered", endpoints=[ep], project=dict(source="lib.rs"))
    root = tempfile.mkdtemp()
    Path(root, "lib.rs").write_text(text)
    if exports is not None:
        Path(root, "pool.wasm").write_bytes(wasm(*exports))
        package["wasm"] = dict(path="pool.wasm")
    scan = dict(workspace=root, status="completed", packages=dict(p=package))
    resolved = source_resolution.resolve(scan)
    closures = {"p::trade": graph}
    ir = _trade_ir(text)
    _LAST_SCAN, _LAST_IR = scan, ir
    with patch.object(llbc_effects, "to_records", side_effect=_to_records_with_quote(text)):
        rows, coverage = llbc_effects.analyze(scan, resolved, closures, ir=ir)
    return {r["predicate"]["operation"]: r for r in rows}, resolved, closures, coverage


def drafts(text, exports=("trade",)):
    return drafts_with(text, closure(text), exports=exports)


def search(text, operation="storage_reconciliation", exports=("trade",)):
    rows, resolved, closures, _ = drafts(text, exports)
    try:
        with patch.object(llbc_effects, "extract", return_value=_LAST_IR), \
                patch.object(llbc_effects, "to_records", side_effect=_to_records_with_quote(text)):
            (row, method, fields, field), = map_drafts.drafts_for([rows[operation]], resolved, closures, scan=_LAST_SCAN)
        prog = map_drafts.program(method, fields, field, row["predicate"]["collection"].get("member"))
        return map_drafts.counterexample(prog, row["predicate"]), prog, row
    finally:
        shutil.rmtree(_LAST_SCAN["workspace"], ignore_errors=True)


class RecordDrafts(unittest.TestCase):
    def test_native_replay_only_promotes_a_confirmed_witness(self):
        def checked(directory, _library, _name, _body, _signature):
            directory.mkdir(parents=True)
            return "s" * 64, "p" * 64

        rows, resolved, closures, _ = drafts(BUGGY)
        row = rows["storage_reconciliation"]
        abi = dict(name="trade", outputs=["i128"], inputs=[
            dict(name="token_in", type="address"), dict(name="amount_in", type="i128"),
            dict(name="token_out", type="address"), dict(name="user", type="address")])
        scan = dict(status="completed", packages={"p": dict(status="discovered", endpoints=[dict(name="trade", abi=abi)])})
        confirmed = dict(status="confirmed", reachability="replayed", input_sha256="i" * 64,
                         source_sha256="r" * 64, command=["cargo", "test"],
                         observed=dict(post_state="96", return_value="5"))
        with tempfile.TemporaryDirectory() as out, \
                patch.object(llbc_effects, "extract", return_value=_LAST_IR), \
                patch.object(llbc_effects, "to_records", side_effect=_to_records_with_quote(BUGGY)), \
                patch("srbl_core.witness_replay.replay", return_value=confirmed), \
                patch("srbl_core.map_drafts._check", side_effect=checked):
            map_drafts.discharge([row], resolved, Path(out), ROOT, closures, scan)
        self.assertEqual(row["status"], "refuted_under_model")
        self.assertEqual(row["reachability"], "replayed")
        self.assertEqual(row["witness_replay"]["observed"]["post_state"], "96")
        self.assertTrue(any("testutils" in assumption for assumption in row["assumptions"]))

        rows, resolved, closures, _ = drafts(BUGGY)
        row = rows["storage_reconciliation"]
        rejected = dict(status="not_reached", input_sha256="i" * 64, source_sha256="r" * 64,
                        command=["cargo", "test"], reason="invocation rejected the aliased addresses")
        with tempfile.TemporaryDirectory() as out, \
                patch.object(llbc_effects, "extract", return_value=_LAST_IR), \
                patch.object(llbc_effects, "to_records", side_effect=_to_records_with_quote(BUGGY)), \
                patch("srbl_core.witness_replay.replay", return_value=rejected):
            map_drafts.discharge([row], resolved, Path(out), ROOT, closures, scan)
        self.assertEqual(row["status"], "open")
        self.assertIn("unchecked_counterexample", row)
        self.assertTrue(any("not reached by native replay" in text for text in row["diagnostics"]))

    def test_contract_address_alias_goes_to_native_replay(self):
        def checked(directory, _library, _name, _body, _signature):
            directory.mkdir(parents=True)
            return "s" * 64, "p" * 64

        # With __check_auth exported the payer may be the contract: the witness aliases user with @pool.
        rows, resolved, closures, _ = drafts(FIXED, ("trade", "__check_auth"))
        row = rows["record_tracks_custody"]
        abi = dict(name="trade", outputs=["i128"], inputs=[
            dict(name="token_in", type="address"), dict(name="amount_in", type="i128"),
            dict(name="token_out", type="address"), dict(name="user", type="address")])
        scan = dict(status="completed", packages={"p": dict(status="discovered", endpoints=[dict(name="trade", abi=abi)])})
        confirmed = dict(status="confirmed", reachability="replayed", input_sha256="i" * 64,
                         source_sha256="r" * 64, command=["cargo", "test"],
                         observed=dict(post_state="96", return_value="5"))
        with tempfile.TemporaryDirectory() as out, \
                patch.object(llbc_effects, "extract", return_value=_LAST_IR), \
                patch.object(llbc_effects, "to_records", side_effect=_to_records_with_quote(FIXED)), \
                patch("srbl_core.witness_replay.replay", return_value=confirmed) as replay, \
                patch("srbl_core.map_drafts._check", side_effect=checked), \
                patch("srbl_core.map_drafts.CUSTODY_OLEAN", "COLLECTIONS.md"):
            map_drafts.discharge([row], resolved, Path(out), ROOT, closures, _LAST_SCAN)
        witness = replay.call_args.args[6]
        self.assertEqual(witness["arguments"]["user"], witness["arguments"]["@pool"])
        self.assertEqual(row["status"], "refuted_under_model", row.get("diagnostics"))
        self.assertEqual(row["reachability"], "replayed")
        self.assertFalse(any("cannot place" in text for text in row.get("diagnostics", [])))

    @unittest.skipUnless(shutil.which("lake"), "requires the pinned Lean toolchain")
    def test_skipped_guard_or_call_keeps_refutation_open(self):
        rows, resolved, closures, _ = drafts(BUGGY)
        row = rows["storage_reconciliation"]
        with tempfile.TemporaryDirectory() as out, \
                patch.object(llbc_effects, "extract", return_value=_LAST_IR), \
                patch.object(llbc_effects, "to_records", side_effect=_to_records_with_quote(BUGGY)):
            map_drafts.discharge([row], resolved, Path(out), ROOT, closures, _LAST_SCAN)
        self.assertEqual(row["status"], "open")
        self.assertTrue(any("not reached by native replay" in d
                            or "native replay unavailable" in d
                            or "counterexample reachability unchecked: skipped guard/call" in d
                            for d in row["diagnostics"]), row.get("diagnostics"))
        self.assertEqual(row["unchecked_counterexample"]["aliases"], [["token_in", "token_out"]])

    @unittest.skipUnless(shutil.which("lake"), "requires the pinned Lean toolchain")
    def test_unrealizable_opaque_delta_keeps_conditional_refutation_open(self):
        rows, resolved, closures, _ = drafts(ZERO_REORDERED)
        row = rows["storage_reconciliation"]
        with tempfile.TemporaryDirectory() as out, \
                patch.object(llbc_effects, "extract", return_value=_LAST_IR), \
                patch.object(llbc_effects, "to_records", side_effect=_to_records_with_quote(ZERO_REORDERED)):
            map_drafts.discharge([row], resolved, Path(out), ROOT, closures, _LAST_SCAN)
        self.assertEqual(row["status"], "open")
        witness = row["conditional_counterexample"]
        self.assertEqual(witness["unless"], dict(coefficients={"amount_out": 1}, equals=0))
        self.assertTrue(any("conditional counterexample" in d for d in row["diagnostics"]),
                        row.get("diagnostics"))

    def test_aliasing_search(self):
        for text in (BUGGY, STALE):
            witness, prog, row = search(text)
            self.assertEqual(witness["aliases"], [["token_in", "token_out"]])
            self.assertEqual(witness["opaque"], ["amount_out"])
            self.assertTrue(prog["record"])
            self.assertEqual(row["predicate"]["collection"]["member"], "balance")
            self.assertEqual([(o["key"], o["sign"], o["amount"]) for o in row["predicate"]["observations"]],
                             [("token_in", 1, "amount_in"), ("token_out", -1, "amount_out")])
        self.assertNotIn("unless", search(BUGGY)[0])
        # The lost delta is computed: the draft fails for every nonzero amount_out.
        witness = search(REORDERED)[0]
        self.assertEqual(witness["unless"], dict(coefficients={"amount_out": 1}, equals=0))
        self.assertIsNone(search(FIXED)[0])
        for text in (BUGGY, STALE, REORDERED, FIXED):
            self.assertIsNone(search(text, "storage_frame")[0])

    def test_custody_search(self):
        for text in (BUGGY, STALE, REORDERED):
            witness, prog, row = search(text, "record_tracks_custody")
            args = witness["arguments"]
            self.assertEqual(args["token_in"], args["token_out"])
            self.assertNotEqual(args["@pool"], args["token_in"])
            self.assertEqual([m["src"] for m in row["predicate"]["moves"]], ["user", "@pool"])
            self.assertIn("Derived from pinned native Charon LLBC", " ".join(row["assumptions"]))
        self.assertIn("unless", search(REORDERED, "record_tracks_custody")[0])
        self.assertIsNone(search(FIXED, "record_tracks_custody")[0])
        # Without the authorization fact the payer may be the contract: a self-move nets zero custody.
        _, prog, row = search(FIXED, "record_tracks_custody")
        predicate = dict(row["predicate"], distinct_from_pool=["token_in", "token_out"])
        witness = map_drafts.counterexample(prog, predicate)
        self.assertEqual(witness["arguments"]["user"], witness["arguments"]["@pool"])

    def test_check_auth_keeps_authorizers_aliasable(self):
        self.assertEqual(state_candidates.wasm_exports(Path("/nonexistent")), None)
        for exports in (("trade", "__check_auth"), None):
            # A pre-verified authorization entry can satisfy the contract's own require_auth:
            # the payer may be the contract, whose self-move nets zero custody.
            witness, _, row = search(FIXED, "record_tracks_custody", exports)
            self.assertEqual(row["predicate"]["distinct_from_pool"], ["token_in", "token_out"])
            self.assertEqual(witness["arguments"]["user"], witness["arguments"]["@pool"])
            self.assertIn("Derived from pinned native Charon LLBC", " ".join(row["assumptions"]))

    def test_burn_on_a_token_client_declines_custody(self):
        text = FIXED.replace("pub fn push(", """pub fn burn_fee(e: &Env, token: &Address, amount: i128) {
    token::StellarAssetClient::new(e, token).burn(&e.current_contract_address(), &amount);
}

pub fn push(""").replace("    push(&e, &token_out, &user, amount_out);\n",
                         "    push(&e, &token_out, &user, amount_out);\n    burn_fee(&e, &token_in, amount_in);\n")
        rows, _, _, coverage = drafts_with(text, closure(text))
        self.assertNotIn("record_tracks_custody", rows, coverage["p::trade"])
        self.assertIn("storage_reconciliation", rows)

    def test_other_client_named_like_a_token_declines_custody(self):
        # A non-token `vault::Client` with a 3-argument transfer, next to a real token move.
        text = FIXED.replace("pub fn push(", """pub fn sweep(e: &Env, vault: &Address, from: &Address, amount: i128) {
    vault::Client::new(e, vault).transfer(from, &e.current_contract_address(), &amount);
}

pub fn push(""").replace("    push(&e, &token_out, &user, amount_out);\n",
                         "    push(&e, &token_out, &user, amount_out);\n    sweep(&e, &token_in, &user, amount_in);\n")
        graph = closure(text)
        self.assertIn("p::vault::{p::vault::Client}::transfer",
                      [s["callee"] for h in graph["helpers"] for s in h["call_sites"]])
        rows, _, _, coverage = drafts_with(text, graph)
        self.assertNotIn("record_tracks_custody", rows, coverage["p::trade"])
        self.assertIn("storage_reconciliation", rows)

    @unittest.skipUnless(shutil.which("lake"), "requires the pinned Lean toolchain")
    def test_lean_settles_record_drafts(self):
        verdicts = {}
        built = (ROOT / "aeneas-bridge" / map_drafts.CUSTODY_OLEAN).is_file()
        # Refutations stay open: their reachability depends on skipped guards and token calls.
        custody = {(label, "record_tracks_custody"): "checked_under_model" if label == "fixed" and built else "open"
                   for label in ("buggy", "stale", "reordered", "fixed")}
        for label, text in (("buggy", BUGGY), ("stale", STALE), ("reordered", REORDERED), ("fixed", FIXED)):
            rows, resolved, closures, _ = drafts(text)
            items = list(rows.values())
            with tempfile.TemporaryDirectory() as out, \
                    patch.object(llbc_effects, "extract", return_value=_LAST_IR), \
                    patch.object(llbc_effects, "to_records", side_effect=_to_records_with_quote(text)):
                map_drafts.discharge(items, resolved, Path(out), ROOT, closures, _LAST_SCAN)
                for row in items:
                    self.assertEqual(row["sha256"], fingerprint({k: v for k, v in row.items() if k != "sha256"}))
                    verdicts[label, row["predicate"]["operation"]] = row["status"]
                    if row["status"] != "open":
                        self.assertEqual(row["replay"], "passed")
                        report = json.loads(Path(out, row["model_report"]).read_text())
                        self.assertEqual(report["assumptions"], row["assumptions"])
        self.assertEqual(verdicts, {
            ("buggy", "storage_frame"): "checked_under_model",
            ("buggy", "storage_reconciliation"): "open",
            ("stale", "storage_frame"): "checked_under_model",
            ("stale", "storage_reconciliation"): "open",
            ("reordered", "storage_frame"): "checked_under_model",
            ("reordered", "storage_reconciliation"): "open",
            ("fixed", "storage_frame"): "checked_under_model",
            ("fixed", "storage_reconciliation"): "checked_under_model",
            **custody})


CARGO = """[package]
name = "record-pool"
version = "0.1.0"
edition = "2021"
[lib]
crate-type = ["cdylib", "rlib"]
[dependencies]
soroban-sdk = "=30.0.0"
[profile.release]
overflow-checks = true
"""


class RepositoryRun(unittest.TestCase):
    @unittest.skipUnless(os.environ.get("SRBL_RECORD_E2E") == "1", "offline SDK 30 strict repository run")
    def test_strict_repo_settles_record_drafts(self):
        verdicts = {}
        for label, text in (("buggy", BUGGY), ("fixed", FIXED)):
            with tempfile.TemporaryDirectory() as temp:
                root = Path(temp)
                (root / "src").mkdir()
                (root / "Cargo.toml").write_text(CARGO)
                (root / "src/lib.rs").write_text(text)
                subprocess.run(["cargo", "generate-lockfile", "--offline"], cwd=root, check=True,
                               capture_output=True)
                subprocess.run([sys.executable, "-B", str(Path(__file__).resolve().parents[1] / "srbl.py"), "repo",
                                "--workspace", str(root), "--soroban-lean", os.environ.get("SRBL_LEAN_HOME", str(ROOT)), "--strict",
                                "--out", str(root / "out")], cwd=root, capture_output=True, timeout=3000)
                report = json.loads((root / "out/repository.json").read_text())
                for row in report["advisory"]:
                    operation = row["id"].split("-")[1] if row["id"].startswith("state-") else None
                    if row["entrypoints"] == ["record-pool::trade"] and operation in (
                            "storage_frame", "storage_reconciliation", "record_tracks_custody"):
                        verdicts[label, operation] = row["status"]
        self.assertEqual(verdicts, {
            ("buggy", "storage_frame"): "checked_under_model",
            ("buggy", "storage_reconciliation"): "open",
            ("buggy", "record_tracks_custody"): "open",
            ("fixed", "storage_frame"): "checked_under_model",
            ("fixed", "storage_reconciliation"): "checked_under_model",
            ("fixed", "record_tracks_custody"): "checked_under_model"})


if __name__ == "__main__":
    unittest.main()
