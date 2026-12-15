"""Portable controls for the per-invocation post-state proposals."""
from hashlib import sha256
import json
from pathlib import Path
import tempfile
import unittest

from srbl_core import repository, repository_report, source_resolution, state_candidates, storage_effects
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError


MAP = (Path(__file__).resolve().parents[1] / "tests/workflow/accounting.rs").read_text()
DIRECT = """
#[contractimpl]
impl Book {
    pub fn move_units(e: Env, owner: Address, peer: Address, n: i128) {
        owner.require_auth();
        let s = e.storage().persistent();
        let x: i128 = s.get(&owner).unwrap_or(0);
        let x_next = x.checked_sub(n).unwrap();
        s.set(&owner, &x_next);
        let y: i128 = s.get(&peer).unwrap_or(0);
        s.set(&peer, &(y + n));
    }
}
"""
SLOTS = """
#[contractimpl]
impl Book {
    pub fn update(e: Env, amount: u64) {
        let s = e.storage().instance();
        let x: u64 = s.get(&Key::Units).unwrap();
        let y: u64 = s.get(&Key::Pending).unwrap();
        s.set(&Key::Units, &(x - amount));
        s.set(&Key::Pending, &y.checked_add(amount).unwrap());
    }
}
"""


def inputs(text, name, typed_output=False):
    row = storage_effects.extract(text, [name], address_keys=True)["endpoints"][name]
    args = [dict(name=k, type=v.lower()) for k, v in row["inputs"].items()]
    outputs = storage_effects.result_types(row["output"]) if typed_output else []
    ep = dict(name=name, abi=dict(name=name, inputs=args, outputs=outputs))
    package = dict(status="discovered", endpoints=[ep], project=dict(source="lib.rs"))
    with tempfile.TemporaryDirectory() as root:
        Path(root, "lib.rs").write_text(text)
        scan = dict(workspace=root, status="completed", packages=dict(p=package))
        resolved = source_resolution.resolve(scan)
    return scan, resolved, {"p::"+name: dict(status="complete", sha256="d"*64)}


def goals(text=DIRECT, name="move_units"):
    return [r["predicate"] for r in state_candidates.infer(*inputs(text, name))]


class StateCandidates(unittest.TestCase):
    def test_repository_advice_is_never_requirement_credit(self):
        scan, _, _ = inputs(DIRECT, "move_units")
        with tempfile.TemporaryDirectory() as root:
            scan["workspace"] = root
            Path(root, "lib.rs").write_text(DIRECT)
            index = repository.index_sources(scan)
            plan = dict(selected=["p::move_units"])
            data = repository.collect(scan, plan, [], Path(root), Path(root), index=index, effects="text")
        report = repository_report.summary(dict(repository=data, independent_judge=False, obligations=[],
                                                 require_coverage=True, mode="offline", status="incomplete",
                                                 exit_code=3, assumptions=[], diagnostics=[]))
        advice = [r for r in report["advisory"] if r["id"].startswith("state-storage_")]
        self.assertEqual(len(advice), 3)
        self.assertEqual({r["disposition"] for r in advice}, {"proof_open"})
        self.assertEqual(report["uncovered"], ["p::move_units"])
        self.assertFalse(report["requirements"])
        self.assertEqual(report["storage_inference"]["p::move_units"],
                         dict(status="drafted", drafts=3, outputs=[]))
        self.assertIn("Storage inference coverage", repository_report._markdown(report))

    def test_map_reads_local_changes_and_commit(self):
        frame, delta, total = goals(MAP, "transfer")
        self.assertEqual(frame["operation"], "storage_frame")
        self.assertEqual(frame["collection"], dict(kind="map", storage="persistent", field="DataKey::Balances",
                                                  value_type="u128", key_type="Address"))
        self.assertEqual(frame["relation"]["excluding"], ["from", "to"])
        self.assertEqual(delta["operation"], "storage_reconciliation")
        self.assertEqual(delta["observations"], [
            dict(read=1, key="from", amount="amount", sign=-1, write=2, commit=5),
            dict(read=3, key="to", amount="amount", sign=1, write=4, commit=5)])
        self.assertEqual(total["operation"], "storage_conservation")
        self.assertEqual(total["relation"]["over"], "distinct_runtime_keys")

    def test_mixed_shapes_and_no_persistence(self):
        predicates = goals(MAP, "deposit")
        self.assertEqual({p["collection"]["kind"] for p in predicates}, {"slot", "map", "slot_and_map"})
        self.assertEqual([p["operation"] for p in predicates].count("storage_reconciliation"), 2)
        self.assertFalse(any(p["operation"] == "storage_conservation" for p in predicates))
        store = "store.set(&DataKey::Balances, &balances);"
        for replacement in ("", "store.set(&DataKey::Other, &balances);", store + store):
            self.assertFalse(goals(MAP.replace(store, replacement), "transfer"))
        frame, = goals(MAP.replace("unwrap_or(0)", "unwrap_or(1)"), "transfer")
        self.assertEqual(frame["operation"], "storage_frame")

    def test_paired_aggregate_requires_unambiguous_matching_delta(self):
        def paired(text, method="deposit"):
            return [p for p in goals(text, method) if p["operation"] == "storage_total_reconciliation"]

        renamed = MAP.replace("TotalShares", "Issued").replace("Balances", "Units")
        for operation, sign in (("deposit", 1), ("withdraw", -1)):
            paired_goal, = paired(renamed, operation)
            self.assertEqual(paired_goal["collection"]["total"], "DataKey::Issued")
            self.assertEqual(paired_goal["collection"]["field"], "DataKey::Units")
            self.assertEqual(paired_goal["observations"]["total"][0]["sign"], sign)
            self.assertEqual(paired_goal["observations"]["balances"][0]["sign"], sign)
            self.assertEqual(paired_goal["relation"]["over"], "distinct_runtime_keys")
        self.assertFalse(paired(MAP.replace("prior + amount", "prior - amount")))
        independent = MAP.replace("amount: u128", "amount: u128, extra: u128").replace(
            "prior + amount", "prior + extra")
        self.assertFalse(paired(independent))
        other_store = MAP
        for op in ("get", "set"):
            access = f".{op}(&DataKey::TotalShares"
            other_store = other_store.replace("store" + access, "env.storage().instance()" + access)
        self.assertFalse(paired(other_store))
        ambiguous = MAP.replace("let total: u128", """
            let mut other: Map<Address, u128> = store.get(&DataKey::Other).unwrap();
            let old = other.get(account.clone()).unwrap_or(0);
            other.set(account.clone(), old + amount);
            store.set(&DataKey::Other, &other);
            let total: u128""")
        self.assertEqual(sum(p["operation"] == "storage_reconciliation" for p in goals(ambiguous, "deposit")), 3)
        self.assertFalse(paired(ambiguous))

    def test_address_keys_and_nonzero_net(self):
        frame, delta, total = goals()
        self.assertEqual(frame["relation"]["excluding"], ["owner", "peer"])
        self.assertEqual(delta["relation"]["eq"][1]["add"][1]["sum_matching_key"], [
            dict(key="owner", sign=-1, amount="n"), dict(key="peer", sign=1, amount="n")])
        self.assertEqual(total["collection"]["kind"], "address")
        independent = DIRECT.replace("n: i128", "n: i128, m: i128").replace("y + n", "y + m")
        frame, delta = goals(independent)
        self.assertEqual(delta["observations"][1]["amount"], "m")
        frame, = goals(DIRECT.replace("y + n", "n"))
        self.assertEqual(frame["operation"], "storage_frame")

    def test_repeated_key_retains_each_delta(self):
        text = DIRECT.replace("s.get(&peer)", "s.get(&owner)").replace("s.set(&peer", "s.set(&owner")
        frame, delta, total = goals(text)
        self.assertEqual(frame["relation"]["excluding"], ["owner"])
        self.assertEqual([term["key"] for term in delta["observations"]], ["owner", "owner"])
        self.assertEqual(total["relation"]["over"], "distinct_runtime_keys")

    def test_slots_distinct_storage(self):
        frame, delta, total = goals(SLOTS, "update")
        self.assertEqual(frame["collection"]["kind"], "slot")
        self.assertEqual(delta["relation"]["arithmetic"], "Int")
        self.assertEqual(total["collection"]["storage"], "instance")
        split = SLOTS.replace("s.get(&Key::Units", "e.storage().temporary().get(&Key::Units").replace(
            "s.set(&Key::Units", "e.storage().temporary().set(&Key::Units")
        predicates = goals(split, "update")
        self.assertEqual({p["collection"]["storage"] for p in predicates}, {"instance", "temporary"})
        self.assertFalse(any(p["operation"] == "storage_conservation" for p in predicates))

    def test_unbound_tail_reads_are_not_origins(self):
        # A read returned directly has no local binding and can supply no delta.
        tail = """
#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, Env};
#[contracttype]
pub enum Key { Units }
#[contract]
pub struct Book;
#[contractimpl]
impl Book {
    pub fn total(e: Env) -> u64 {
        e.storage().instance().get(&Key::Units).unwrap_or(0)
    }
}
"""
        scan, resolved, closures = inputs(tail, "total", typed_output=True)
        rows, coverage = state_candidates.analyze(scan, resolved, closures)
        self.assertEqual(rows, [])
        self.assertEqual(coverage["p::total"]["status"], "no_supported_update")
        # An unbound map read cannot be the local map committed back later.
        fields = dict(tally=dict(key="Key::Tally", storage="instance", type="Map<Address,i128>"))
        row = dict(inputs={}, effects=[dict(op="get", field="tally"),
                                       dict(op="set", field="tally", value="m")])
        self.assertEqual(state_candidates._updates(row, fields), {})

    def test_open_scoped_and_bound(self):
        args = scan, sites, closures = inputs(DIRECT, "move_units")
        rows = state_candidates.infer(*args)
        self.assertEqual(len(rows), len({r["id"] for r in rows}))
        self.assertEqual(rows, json.loads(json.dumps(rows)))
        self.assertEqual(rows, state_candidates.infer(*args))
        for row in rows:
            self.assertEqual([row[k] for k in ("status", "proof", "correspondence")], ["open"]*3)
            self.assertEqual(row["intent"], "inferred")
            self.assertFalse(row["locked"])
            self.assertNotIn("stateful", row)
            self.assertIn("lib.rs#L4", row["citation"])
            self.assertIn(sha256(DIRECT.encode()).hexdigest(), row["citation"])
            self.assertEqual(row["dependencies_sha256"], fingerprint(row["dependencies"]))
            self.assertEqual(row["sha256"], fingerprint({k: v for k, v in row.items() if k != "sha256"}))
        self.assertEqual(state_candidates.infer(*args, selected=[]), [])
        with self.assertRaises(CheckError):
            state_candidates.infer(*args, selected=["p::missing"])
        closures["p::move_units"]["sha256"] = "e"*64
        self.assertNotEqual(rows[0]["dependencies_sha256"],
                            state_candidates.infer(*args)[0]["dependencies_sha256"])
        scan["packages"]["p"]["endpoints"][0]["abi"]["inputs"][0]["type"] = "u32"
        self.assertFalse(state_candidates.infer(*args))
        sites["p::move_units"]["method"] += " "
        with self.assertRaises(CheckError):
            state_candidates.infer(*args)
        sites["p::move_units"]["status"] = "open"
        self.assertFalse(state_candidates.infer(*args))

    def test_unsuitable_body(self):
        scan, _, closures = inputs(DIRECT, "move_units")
        with tempfile.TemporaryDirectory() as root:
            scan["workspace"] = root
            text = DIRECT.replace("owner.require_auth();", "apply(&e);")
            Path(root, "lib.rs").write_text(text)
            resolved = source_resolution.resolve(scan)
            self.assertEqual(resolved["p::move_units"]["status"], "resolved")
            rows, coverage = state_candidates.analyze(scan, resolved, closures)
            self.assertFalse(rows)
            self.assertEqual(coverage["p::move_units"]["status"], "unsupported_effects")
            self.assertEqual(coverage["p::move_units"]["drafts"], 0)
