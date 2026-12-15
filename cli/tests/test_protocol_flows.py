"""Portable controls for protocol observations across resolved Rust methods."""
from hashlib import sha256
import unittest

from srbl_core import protocol_flows
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError


def pin(text):
    return sha256(text.encode()).hexdigest()


def definition(text):
    return dict(status="resolved", method=text, file="src/ledger.rs", line=10, source_sha256=pin(text),
                method_sha256=pin(text))


def callee(text):
    return dict(path="p::util::helper", source=text, file="src/util.rs", line=45,
                source_sha256=pin(text), sha256=pin(text), called_by=["p::act"])


def closure(text):
    return dict(status="partial", helpers=[callee(text)], unresolved=["other"],
                sha256=fingerprint([text, "other"]))


class ProtocolFlows(unittest.TestCase):
    def setUp(self):
        def project(name):
            endpoint = dict(name=name, abi=dict(name=name, inputs=[], outputs=[]))
            return dict(status="discovered", endpoints=[endpoint])
        self.scan = dict(status="completed", packages=dict(p=project("act"), q=project("store")))
        self.resolved = {"p::act": definition("fn act() { helper(); }"),
                         "q::store": definition("fn store() { owner.require_auth(); }")}
        self.closures = {}

    def infer(self):
        return protocol_flows.infer(self.scan, self.resolved, self.closures, selected=["p::act"])

    def test_persistent_and_temporal_storage(self):
        self.closures["p::act"] = closure("""fn helper<K, V>() {
            let store = e.storage().persistent();
            store.get::<K, V>(&key);
            store.set(&key, &total);
            store.extend_ttl(&key, low, high);
            e.storage().temporary().has(&key);
            e.storage().instance().remove(&key);
        }""")
        rows = self.infer()
        self.assertEqual([r["predicate"]["operation"] for r in rows],
                         ["get", "set", "extend_ttl", "has", "has", "remove"])
        self.assertEqual([r["kind"] for r in rows], ["storage", "storage", "ttl", "ttl", "storage", "storage"])
        self.assertEqual(rows[1]["predicate"]["arguments"], ["&total"])
        self.assertTrue(rows[0]["citation"].startswith("src/util.rs#L47 sha256="))
        for row in rows:
            self.assertEqual(row["entrypoints"], ["p::act"])
            self.assertEqual(row["dependencies"]["helper"], "p::util::helper")
            self.assertEqual(row["dependencies"]["called_by"], ["p::act"])
            self.assertEqual(row["dependencies"]["closure_status"], "partial")
            self.assertEqual(row["dependencies_sha256"], fingerprint(row["dependencies"]))
            self.assertEqual(row["sha256"], fingerprint({k: v for k, v in row.items() if k != "sha256"}))
            self.assertFalse(row["locked"])
            self.assertEqual((row["source"], row["intent"]), ("inferred", "inferred"))
            self.assertEqual({row[k] for k in ("status", "proof", "correspondence")}, {"open"})

    def test_peer_binding_remains_unresolved(self):
        self.closures["p::act"] = closure("""fn helper() {
            let mut client = remote::PeerClient::new(&env, &storage::peer(env));
            client.try_store(&value);
            PeerClient::new(&env, &another).store(&other);
            env.invoke_contract::<()>(&peer, &Symbol::new(&env, "store"), args);
            env.try_invoke_contract::<u32, Error>(&peer, &dynamic, args);
        }""")
        bound, inline, direct, dynamic = self.infer()
        self.assertEqual(bound["predicate"]["peer"], "storage::peer(env)")
        self.assertEqual(bound["predicate"]["failure"], "inspect_result")
        self.assertEqual(inline["predicate"]["peer"], "another")
        self.assertEqual(direct["predicate"]["symbol"], "store")
        self.assertEqual(direct["dependencies"]["binding"], "unresolved")
        self.assertEqual(list(direct["dependencies"]["possible_targets"]), ["q::store"])
        self.assertIsNone(dynamic["predicate"]["symbol"])
        self.assertFalse(dynamic["dependencies"]["possible_targets"])
        self.closures["q::store"] = closure("fn helper() {}")
        changed = self.infer()
        self.assertNotEqual(bound["sha256"], changed[0]["sha256"])
        self.assertEqual(dynamic["sha256"], changed[-1]["sha256"])

    def test_root_authorization_and_local_key(self):
        self.resolved["p::act"] = definition("""fn act() {
            owner.require_auth();
            e.storage().instance().set(&owner, &n);
        }""")
        auth, write = self.infer()
        self.assertIsNone(auth["dependencies"]["helper"])
        self.assertTrue(auth["citation"].startswith("src/ledger.rs#L11 sha256="))
        self.assertEqual(auth["dependencies"]["same_key_writes"][0]["position"], "later")
        self.assertEqual(auth["dependencies"]["dominance"], "unresolved")
        self.assertEqual(write["predicate"]["key"], "owner")

    def test_ignore_unbound_calls(self):
        for text in ('fn helper() { stringify!(e.storage().instance().set(&key, &n)); }',
                     'fn helper() { let x = "owner.require_auth()"; /* owner.require_auth(); */ }',
                     'fn helper() { let mut s = e.storage().instance(); s = other; s.get(&key); }',
                     'fn helper() { let t = Client::new(&env, &peer); let t: Map = other; t.get(&v); }',
                     'fn helper() { fn local() { owner.require_auth(); } }'):
            with self.subTest(text=text):
                self.closures["p::act"] = closure(text)
                self.assertEqual(self.infer(), [])

    def test_identity_and_missing_root(self):
        helper = closure("fn helper() { owner.require_auth(); }")
        self.closures["p::act"] = helper
        self.assertEqual(len(self.infer()), 1)
        helper["helpers"][0]["source"] += " "
        with self.assertRaisesRegex(CheckError, "changed protocol"):
            self.infer()
        self.resolved["p::act"] = dict(status="open")
        self.assertFalse(self.infer())
        with self.assertRaises(CheckError):
            protocol_flows.infer(self.scan, self.resolved, {}, ["other"])
