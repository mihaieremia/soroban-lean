"""Contracttype arguments, tuple-variant keys, helper-result members and closure gap policy."""
import shutil
import tempfile
import unittest
from pathlib import Path

from srbl_core import source_resolution, state_candidates, storage_helpers
from test_record_drafts import closure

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


if __name__ == "__main__":
    unittest.main()
