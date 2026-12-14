"""Contracttype arguments, tuple-variant keys, helper-result members and closure gap policy."""
import shutil
import tempfile
import unittest
from pathlib import Path

from srbl_core import keyed_drafts, source_resolution, state_candidates, storage_helpers
from test_record_drafts import ROOT, closure

SOURCE = """#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, panic_with_error, Env};

#[contracttype]
#[derive(Clone)]
pub struct MarketKey {
    pub id: u32,
}

#[contracttype]
#[derive(Clone)]
pub struct Snapshot {
    pub cash: i128,
    pub debt: i128,
}

#[contracttype]
pub enum Slot {
    State(MarketKey),
}

pub fn read_snapshot(env: &Env, market: &MarketKey) -> Snapshot {
    env.storage()
        .persistent()
        .get(&Slot::State(market.clone()))
        .unwrap_or_else(|| panic_with_error!(env, Error::Missing))
}

pub fn load_snapshot(env: &Env, market: &MarketKey) -> Snapshot {
    let snapshot = read_snapshot(env, market);
    renew(env, market);
    snapshot
}

pub fn renew(env: &Env, market: &MarketKey) {
    let storage = env.storage().persistent();
    storage.extend_ttl(&Slot::State(market.clone()), 10, 20);
}

pub fn cash(env: &Env, market: &MarketKey) -> i128 {
    load_snapshot(env, market).cash
}

#[contract]
pub struct Book;

#[contractimpl]
impl Book {
    pub fn get_cash(env: Env, market: MarketKey) -> i128 {
        cash(&env, &market)
    }
}
"""


def analyze(text, graph, guards=None):
    ep = dict(name="get_cash", abi=dict(name="get_cash", outputs=["i128"], inputs=[
        dict(name="market", type={"udt": {"name": "MarketKey"}})]))
    package = dict(status="discovered", endpoints=[ep], project=dict(source="lib.rs"))
    root = tempfile.mkdtemp()
    Path(root, "lib.rs").write_text(text)
    scan = dict(workspace=root, status="completed", packages=dict(p=package))
    resolved = source_resolution.resolve(scan)
    if guards is not None:
        resolved["p::get_cash"].update(guards=guards, assumptions=[g["assumption"] for g in guards])
    rows, coverage = state_candidates.analyze(scan, resolved, {"p::get_cash": graph})
    shutil.rmtree(root)
    return coverage["p::get_cash"]


class KeyedViews(unittest.TestCase):
    def graph(self):
        return closure(SOURCE, root="p::get_cash")

    def test_member_of_keyed_read(self):
        detail = analyze(SOURCE, self.graph())
        # The view extracts; it writes nothing, so there is nothing to draft.
        self.assertEqual(detail["status"], "no_supported_update", detail.get("diagnostics"))
        self.assertEqual([h["path"] for h in detail["inlined_helpers"]],
                         ["p::cash", "p::load_snapshot", "p::read_snapshot", "p::renew"])

    def test_typed_keyed_effects(self):
        text, _, _ = storage_helpers.expand("pub fn get_cash" + SOURCE.split("pub fn get_cash")[1].rsplit("}", 1)[0],
                                         "get_cash", self.graph())
        from srbl_core import storage_effects
        analysis = storage_effects.extract(text, ["get_cash"], address_keys=True,
                                           helpers=storage_helpers.Helpers(self.graph()))
        self.assertEqual(analysis["status"], "supported", analysis["diagnostics"])
        get, = [e for e in analysis["endpoints"]["get_cash"]["effects"] if e["op"] == "get"]
        self.assertEqual((get["field"], get["address"]), ("state", "market"))
        self.assertEqual(analysis["fields"]["state"], dict(key="Slot::State(_)", storage="persistent",
                                                           type="Snapshot"))
        self.assertEqual(analysis["endpoints"]["get_cash"]["record_members"], {"Snapshot.cash": "i128"})

    def test_closure_gap_policy(self):
        event = "p::events::publish: generated or unsupported declaration at events.rs#L4-L4 sha256=" + "e" * 64
        own = "p::get_cash: generated or unsupported declaration at lib.rs#L60-L60 sha256=" + "f" * 64
        call = "p::ops::run: 1 unresolved calls"
        for gaps, guarded, usable in (([event], False, True), ([own], False, False), ([own], True, True),
                                      ([event, call], True, False)):
            graph = dict(self.graph(), status="partial", unresolved=gaps)
            self.assertEqual(storage_helpers.closure_gaps(graph, guarded)[0], usable, gaps)
        graph = dict(self.graph(), status="partial", unresolved=[event, call])
        detail = analyze(SOURCE, graph)
        self.assertIn("helper-expanded: helper closure is partial: p::ops::run: 1 unresolved calls",
                      detail["diagnostics"])
        detail = analyze(SOURCE, dict(self.graph(), status="partial", unresolved=[own]),
                         guards=[dict(attribute="only_owner", version="0.8.0", assumption="owner_auth",
                                      precondition="the owner authorizes", model="Ownable")])
        self.assertEqual(detail["status"], "no_supported_update", detail.get("diagnostics"))


CREDIT = SOURCE.replace("""pub fn cash(env: &Env, market: &MarketKey) -> i128 {
    load_snapshot(env, market).cash
}""", """pub fn cash(env: &Env, market: &MarketKey) -> i128 {
    load_snapshot(env, market).cash
}

pub fn write_snapshot(env: &Env, market: &MarketKey, snapshot: &Snapshot) {
    env.storage().persistent().set(&Slot::State(market.clone()), snapshot);
}

pub fn credit(env: &Env, market: &MarketKey, amount: i128) {
    let mut snapshot = read_snapshot(env, market);
    snapshot.cash = snapshot.cash.checked_add(amount).unwrap();
    write_snapshot(env, market, &snapshot);
}""").replace("""    pub fn get_cash(env: Env, market: MarketKey) -> i128 {
        cash(&env, &market)
    }""", """    pub fn get_cash(env: Env, market: MarketKey, amount: i128) {
        credit(&env, &market, amount);
    }""")


class KeyedMembers(unittest.TestCase):
    def test_member_reconciliation_and_reasons(self):
        ep = dict(name="get_cash", abi=dict(name="get_cash", outputs=[], inputs=[
            dict(name="market", type={"udt": {"name": "MarketKey"}}), dict(name="amount", type="i128")]))
        package = dict(status="discovered", endpoints=[ep], project=dict(source="lib.rs"))
        root = tempfile.mkdtemp()
        Path(root, "lib.rs").write_text(CREDIT)
        scan = dict(workspace=root, status="completed", packages=dict(p=package))
        resolved = source_resolution.resolve(scan)
        rows, coverage = state_candidates.analyze(scan, resolved, {"p::get_cash": closure(CREDIT, root="p::get_cash")})
        shutil.rmtree(root)
        keyed = [r for r in rows if r["predicate"]["operation"] == "keyed_member_reconciliation"]
        self.assertEqual(len(keyed), 1, coverage["p::get_cash"])
        predicate = keyed[0]["predicate"]
        self.assertEqual((predicate["collection"]["member"], predicate["collection"]["key"]), ("cash", "market"))
        self.assertEqual(predicate["relation"]["eq"][1]["add"][1]["sum"], [dict(sign=1, amount="amount")])
        # The untouched member reconciles to itself and gets no draft.
        self.assertNotIn("debt", " ".join(coverage["p::get_cash"].get("keyed_members", [])))
        self.assertEqual([s["op"] for s in predicate["observations"]["flow"]], ["read", "add", "copy"])
        if shutil.which("lake"):
            with tempfile.TemporaryDirectory() as out:
                keyed_drafts.discharge(keyed, Path(out), ROOT)
            self.assertEqual(keyed[0]["status"], "checked_under_model", keyed[0].get("diagnostics"))


FEE = CREDIT.replace("""pub fn credit(env: &Env, market: &MarketKey, amount: i128) {
    let mut snapshot = read_snapshot(env, market);
    snapshot.cash = snapshot.cash.checked_add(amount).unwrap();
    write_snapshot(env, market, &snapshot);
}""", """pub fn net(gross: i128, fee: i128, charged: bool) -> i128 {
    if !charged || fee == 0 {
        return gross;
    }
    gross.checked_sub(fee).unwrap()
}

pub fn credit(env: &Env, market: &MarketKey, amount: i128) {
    let mut snapshot = read_snapshot(env, market);
    let fee = 7i128;
    let charged = amount > 100;
    let paid = net(amount, fee, charged);
    if paid > 0 {
        check(paid);
    }
    snapshot.cash = snapshot.cash.checked_add(paid).unwrap();
    write_snapshot(env, market, &snapshot);
}

pub fn check(paid: i128) {
    assert!(paid >= 0);
}""")


class KeyedPaths(unittest.TestCase):
    def run_scan(self, text):
        ep = dict(name="get_cash", abi=dict(name="get_cash", outputs=[], inputs=[
            dict(name="market", type={"udt": {"name": "MarketKey"}}), dict(name="amount", type="i128")]))
        package = dict(status="discovered", endpoints=[ep], project=dict(source="lib.rs"))
        root = tempfile.mkdtemp()
        Path(root, "lib.rs").write_text(text)
        scan = dict(workspace=root, status="completed", packages=dict(p=package))
        resolved = source_resolution.resolve(scan)
        graph = closure(text, root="p::get_cash")
        expanded, _ = storage_helpers.extended_paths(
            "pub fn get_cash" + text.split("pub fn get_cash")[1].rsplit("}", 1)[0], "get_cash", graph)
        shutil.rmtree(root)
        return expanded

    def test_guard_clause_splits_into_complementary_paths(self):
        paths = self.run_scan(FEE)
        self.assertEqual(len(paths), 2)
        conditions = [c for _, cs in paths for c in cs]
        self.assertEqual({c["holds"] for c in conditions}, {True, False})
        self.assertEqual(len({c["condition"] for c in conditions}), 1)
        terms = []
        for analysis, _ in paths:
            self.assertEqual(analysis["status"], "supported", analysis["diagnostics"])
            row = analysis["endpoints"]["get_cash"]
            # The storage-free `if` stays a checked frame branch.
            self.assertIn("branch", {e.get("kind") for e in row["effects"]})
            (predicate, _), = list(keyed_drafts.goals(row, analysis["fields"]))
            terms.append(predicate["relation"]["eq"][1]["add"][1]["sum"])
        self.assertEqual(terms[0], [dict(sign=1, amount="amount")])
        self.assertEqual(terms[1], [dict(sign=1, amount="amount"), dict(constant=-7)])
        if shutil.which("lake"):
            for (analysis, _), sums in zip(paths, terms):
                row = analysis["endpoints"]["get_cash"]
                (predicate, description), = list(keyed_drafts.goals(row, analysis["fields"]))
                item = dict(id="k", status="open", predicate=predicate, assumptions=[], sha256="0")
                with tempfile.TemporaryDirectory() as out:
                    keyed_drafts.discharge([item], Path(out), ROOT)
                self.assertEqual(item["status"], "checked_under_model", item.get("diagnostics"))

    def test_branch_that_writes_storage_fails_closed(self):
        writes = FEE.replace("        check(paid);\n", "        write_snapshot(env, market, &snapshot);\n")
        paths = self.run_scan(writes)
        for analysis, _ in paths:
            self.assertEqual(analysis["status"], "blocked")
            self.assertTrue(any("storage" in d for d in analysis["diagnostics"]), analysis["diagnostics"])


if __name__ == "__main__":
    unittest.main()
