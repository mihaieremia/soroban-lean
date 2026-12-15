"""Portable controls for protocol hypotheses. They never confer proof credit."""
import json
from pathlib import Path
import unittest

from srbl_core import protocol
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError


def inventory(*names):
    endpoints = [dict(name=name, abi=dict(name=name, inputs=[], outputs=[])) for name in names]
    return dict(status="completed", packages={"p": dict(status="discovered", endpoints=endpoints,
                                                         project=dict(source="src/lib.rs"))})


def observe(body, *extra):
    text = "pub fn act(env: Env, owner: Address) {\n" + body + "\n}"
    rows = protocol.infer(inventory("act", *extra), {"p": text}, ["p::act"])
    return [r for r in rows if r["id"].startswith("protocol-")]


class ProtocolTests(unittest.TestCase):
    def test_auth_citations(self):
        rows = observe("""// owner.require_auth();
  if allowed { owner.require_auth(); }
  owner.require_auth_for_args((amount, to).into_val(&env));
  env.authorize_as_current_contract(tree);""")
        plain, custom, delegated = rows
        self.assertTrue(plain["citation"].startswith("src/lib.rs#L3:C22 sha256="))
        self.assertEqual(plain["predicate"]["principal"], "owner")
        self.assertEqual(plain["predicate"]["scope"], "current_invocation")
        self.assertEqual(custom["predicate"]["scope"], "(amount,to).into_val(&env)")
        self.assertEqual(delegated["predicate"]["entries"], "tree")
        self.assertEqual(json.loads(json.dumps(rows)), rows)
        for row in rows:
            self.assertEqual(row["sha256"], fingerprint({k: v for k, v in row.items() if k != "sha256"}))
            self.assertTrue(row["assumptions"])
            self.assertEqual(row["source"], "inferred")
            self.assertEqual(row["intent"], "inferred")
            self.assertFalse(row["locked"])
            self.assertEqual({row[k] for k in ("status", "proof", "correspondence")}, {"open"})

    def test_ttl_and_durability(self):
        temp, persist, instance, seen = observe("""
        let temp = env.storage().temporary();
        temp.extend_ttl(&3u32, 1000, 5000);
        env.storage().persistent().extend_ttl(&Key::O(owner), low, high);
        env.storage().instance().extend_ttl(20, 200);
        temp.has(&3u32);
        env.storage().persistent().has(&3u32);
        other.extend_ttl(20, 200);
        """)
        self.assertEqual(temp["predicate"], dict(operation="extend_ttl", storage="temporary",
                                                key="3u32", threshold="1000", extend_to="5000",
                                                condition="live_below_threshold"))
        self.assertEqual(persist["predicate"]["key"], "Key::O(owner)")
        self.assertIsNone(instance["predicate"]["key"])
        self.assertEqual(seen["predicate"]["after_expiry"], "missing")

    def test_peer(self):
        direct, dynamic, client = observe("""
        env.invoke_contract::<()>(&peer, &symbol_short!("accept"), vec![&env, v]);
        env.try_invoke_contract::<u32, Error>(&other, &symbol, args);
        let id = remote::TokenClient::new(&env, &token);
        id.try_move(&owner, &next, &amount);
        """, "accept", "move")
        self.assertEqual(list(direct["dependencies"]["possible_targets"]), ["p::accept"])
        self.assertEqual(direct["dependencies"]["binding"], "unresolved")
        self.assertEqual(direct["predicate"]["arguments"], ["vec![&env,v]"])
        self.assertEqual(direct["predicate"]["failure"], "abort_frame")
        self.assertEqual(direct["predicate"]["outer_abort"], "rollback_nested_writes")
        self.assertEqual(dynamic["dependencies"]["possible_targets"], {})
        self.assertIsNone(dynamic["predicate"]["symbol"])
        self.assertEqual(dynamic["predicate"]["failure"], "inspect_result")
        self.assertEqual(client["predicate"]["peer"], "token")
        self.assertEqual(client["predicate"]["symbol"], "move")

    def test_inactive_comments_strings_and_ambiguous_names(self):
        self.assertFalse(observe('/* /* x */ owner.require_auth(); */ let s = r#"owner.require_auth()"#;'))
        self.assertFalse(observe("} pub fn act(env: Env, owner: Address) { owner.require_auth();"))
        with self.assertRaises(CheckError):
            protocol.infer(inventory("act"), {"p": ""}, ["p::missing"])

    def test_scope_and_dependency_change(self):
        text = """pub fn act(env: Env, owner: Address) { owner.require_auth(); }
        pub fn other(env: Env, owner: Address) { owner.require_auth(); }"""
        scan = inventory("act", "other")
        first = protocol.infer(scan, {"p": text}, ["p::act"])
        changed = protocol.infer(scan, {"p": text + " "}, ["p::act"])
        self.assertEqual([r["entrypoints"] for r in first if r["kind"] == "authorization"], [["p::act"]])
        self.assertNotEqual(first, changed)

    def test_scoped_storage_and_auth_order(self):
        row, = observe("""
        let s = env.storage().temporary();
        s.set(&owner, &n);
        if authorized { owner.require_auth(); }
        { let s = env.storage().persistent(); s.set(&owner, &n); }
        s.remove(&owner);
        """)
        writes = row["dependencies"]["same_key_writes"]
        self.assertEqual([(w["storage"], w["position"]) for w in writes],
                         [("temporary", "earlier"), ("persistent", "later"), ("temporary", "later")])
        self.assertEqual(row["dependencies"]["dominance"], "unresolved")

    def test_client_chain_and_non_executing_context(self):
        row, = observe("let _ = stringify!(owner.require_auth()); PeerClient::new(&env, &peer).save(&n);")
        self.assertEqual(row["predicate"]["peer"], "peer")
        self.assertEqual(row["predicate"]["symbol"], "save")
        self.assertFalse(observe("fn inner(owner: Address) { owner.require_auth(); }"))

    def test_peer_dependency_invalidation(self):
        scan = inventory("act")
        scan["packages"]["q"] = inventory("save")["packages"]["p"]
        sources = {"p": "pub fn act(env: Env, peer: Address) { PeerClient::new(&env,&peer).save(); }",
                   "q": "pub fn save(env: Env) {}"}
        first, = protocol.infer(scan, sources, ["p::act"])
        sources["q"] += " "
        second, = protocol.infer(scan, sources, ["p::act"])
        self.assertEqual(list(first["dependencies"]["possible_targets"]), ["q::save"])
        self.assertEqual(first["citation"], second["citation"])
        self.assertNotEqual(first["dependencies_sha256"], second["dependencies_sha256"])
        self.assertNotEqual(first["sha256"], second["sha256"])

    def test_accounting_and_protocol_share_a_selected_method(self):
        text = (Path(__file__).resolve().parents[2] / "tests/transfer/src/lib.rs").read_text()
        scan = inventory("transfer")
        abi = scan["packages"]["p"]["endpoints"][0]["abi"]
        abi["inputs"] = [dict(name=name, type="u64" if name == "amount" else "address")
                         for name in ("from", "to", "amount", "hook")]
        rows = protocol.infer(scan, {"p": text})
        by_kind = {row["kind"]: row for row in rows}
        self.assertEqual(set(by_kind), {"authorization", "cross_contract", "accounting"})
        self.assertEqual(by_kind["accounting"]["stateful"]["kind"], "transfer")
        self.assertEqual(by_kind["cross_contract"]["predicate"]["symbol"], "check")
        self.assertEqual(by_kind["authorization"]["predicate"]["principal"], "from")
        self.assertEqual({row["proof"] for row in rows}, {"open"})
