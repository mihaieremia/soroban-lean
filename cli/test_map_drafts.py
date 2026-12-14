"""Inferred map drafts are settled only by a checked Lean proof or a checked counterexample."""
import copy
from hashlib import sha256
from pathlib import Path
import re
import shutil
import tempfile
import unittest

from srbl_core import map_drafts, source_resolution, state_candidates, storage_effects
from srbl_core.evidence import fingerprint

ROOT = Path(__file__).resolve().parents[1]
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


def drafts(text):
    row = storage_effects.extract(text, ["swap"], address_keys=True)["endpoints"]["swap"]
    args = [dict(name=k, type=v.lower()) for k, v in row["inputs"].items()]
    ep = dict(name="swap", abi=dict(name="swap", inputs=args, outputs=[]))
    package = dict(status="discovered", endpoints=[ep], project=dict(source="lib.rs"))
    root = tempfile.mkdtemp()
    Path(root, "lib.rs").write_text(text)
    scan = dict(workspace=root, status="completed", packages=dict(p=package))
    resolved = source_resolution.resolve(scan)
    rows, _ = state_candidates.analyze(scan, resolved, {"p::swap": dict(status="complete", sha256="d" * 64)})
    shutil.rmtree(root)
    return {r["predicate"]["operation"]: r for r in rows}, resolved


def closure(text, names):
    helpers = []
    for name in names:
        match = re.search(r"\bfn " + name + r"\b", text)
        start, depth = text.index("{", match.end()), 0
        for end in range(start, len(text)):
            depth += {"{": 1, "}": -1}.get(text[end], 0)
            if not depth:
                source = text[match.start():end + 1]
                line = text.count("\n", 0, match.start()) + 1
                helpers.append(dict(path="p::" + name, source=source,
                                    sha256=sha256(source.encode()).hexdigest(),
                                    called_by=["p::swap"], file="lib.rs", line=line,
                                    citation=f"lib.rs#L{line}"))
                break
    return dict(status="complete", root=dict(path="p::swap"), helpers=helpers, sha256="c" * 64)


def extended_drafts(text, helper_names=()):
    ep = dict(name="swap", abi=dict(name="swap", outputs=[], inputs=[
        dict(name="token_in", type="address"), dict(name="amount_in", type="i128"),
        dict(name="token_out", type="address"), dict(name="amount_out", type="i128")]))
    package = dict(status="discovered", endpoints=[ep], project=dict(source="lib.rs"))
    root = tempfile.mkdtemp()
    Path(root, "lib.rs").write_text(text)
    scan = dict(workspace=root, status="completed", packages=dict(p=package))
    resolved = source_resolution.resolve(scan)
    closures = {"p::swap": closure(text, helper_names)}
    rows, coverage = state_candidates.analyze(scan, resolved, closures)
    shutil.rmtree(root)
    return {r["predicate"]["operation"]: r for r in rows}, resolved, closures, coverage


def search(text, operation):
    rows, resolved = drafts(text)
    (row, method, fields, field), = [d for d in map_drafts.drafts_for([rows[operation]], resolved)]
    prog = map_drafts.program(method, fields, field)
    return map_drafts.counterexample(prog, row["predicate"]), prog


class MapDrafts(unittest.TestCase):
    def test_storage_handle_helper_is_detected_and_fails_closed(self):
        rows, _, _, coverage = extended_drafts(HIDDEN_WRITE, ("hidden",))
        self.assertEqual(rows, {})
        detail = coverage["p::swap"]
        self.assertEqual([h["path"] for h in detail["inlined_helpers"]], ["p::hidden"])
        self.assertTrue(any("p::hidden" in diagnostic for diagnostic in detail["diagnostics"]), detail)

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
        rows, resolved = drafts(FIXED)
        row = copy.deepcopy(rows["storage_reconciliation"])
        row["predicate"]["observations"][1]["sign"] = 1
        _, prog = search(FIXED, "storage_reconciliation")
        self.assertIsNotNone(map_drafts.counterexample(prog, row["predicate"]))

    def test_out_of_subset_is_unsupported(self):
        rows, resolved = drafts(FIXED)
        (_, method, fields, field), = map_drafts.drafts_for([rows["storage_reconciliation"]], resolved)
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
        for label, text in (("buggy", BUGGY), ("fixed", FIXED)):
            rows, resolved = drafts(text)
            items = list(rows.values())
            with tempfile.TemporaryDirectory() as out:
                map_drafts.discharge(items, resolved, Path(out), ROOT)
                for row in items:
                    self.assertEqual(row["sha256"], fingerprint({k: v for k, v in row.items() if k != "sha256"}))
                    verdicts[label, row["predicate"]["operation"]] = row["status"]
                    if row["status"] != "open":
                        self.assertEqual(row["replay"], "passed")
                        self.assertTrue(Path(out, row["model_report"]).is_file())
        self.assertEqual(verdicts, {
            ("buggy", "storage_frame"): "checked_under_model",
            ("buggy", "storage_reconciliation"): "refuted_under_model",
            ("fixed", "storage_frame"): "checked_under_model",
            ("fixed", "storage_reconciliation"): "checked_under_model"})


if __name__ == "__main__":
    unittest.main()
