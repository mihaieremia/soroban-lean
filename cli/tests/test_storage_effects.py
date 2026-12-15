"""Portable controls for the storage inventory. No Cargo or Lean is needed."""
from hashlib import sha256
import json
from pathlib import Path
import unittest

from srbl_core.storage_effects import extract


ACCOUNTING = (Path(__file__).resolve().parents[2] / "tests/workflow/accounting.rs").read_text()


class StorageEffectsTests(unittest.TestCase):
    def test_accounting(self):
        report = extract(ACCOUNTING)
        self.assertEqual(report["status"], "supported", report["diagnostics"])
        self.assertEqual(report["correspondence"], "open")
        self.assertEqual(report["source_sha256"], sha256(ACCOUNTING.encode()).hexdigest())
        self.assertEqual(report["fields"], {
            "totalShares": dict(storage="persistent", key="DataKey::TotalShares", type="u128"),
            "balances": dict(storage="persistent", key="DataKey::Balances", type="Map<Address,u128>")})
        methods = report["endpoints"]
        self.assertEqual(methods["initialize"]["reads"], [])
        self.assertEqual(methods["initialize"]["writes"], ["balances", "totalShares"])
        for name, op in (("deposit", "+"), ("withdraw", "-")):
            row = methods[name]
            self.assertEqual(row["env"], "env")
            self.assertEqual(row["inputs"], {"account": "Address", "amount": "u128"})
            self.assertEqual(row["local_types"]["prior"], "u128")
            self.assertEqual(row["reads"], row["writes"])
            self.assertEqual(row["effects"][3]["value"], "prior" + op + "amount")
            self.assertEqual(row["effects"][4]["value"], "(total" + op + "amount)")
        transfer = methods["transfer"]
        self.assertEqual(transfer["writes"], ["balances"])
        self.assertEqual([e["op"] for e in transfer["effects"]],
                         ["get", "let", "map_set", "let", "map_set", "set"])
        self.assertEqual(json.loads(json.dumps(report)), report)

    def test_local_mutation_without_store(self):
        source = ACCOUNTING.replace("store.set(&DataKey::Balances, &balances);", "")
        result = extract(source)
        self.assertEqual(result["status"], "supported")
        self.assertEqual(result["endpoints"]["transfer"]["writes"], [])
        self.assertEqual(result["endpoints"]["withdraw"]["writes"], ["totalShares"])

    def test_typed_slots(self):
        source = """
          impl Config {
            pub fn set(e: Env, x: u32) { e.storage().instance().set(&LIMIT, &x); }
            pub fn get(e: Env) -> Option<u32> { e.storage().instance().get(&LIMIT) }
            pub fn clear(e: Env) { e.storage().instance().remove(&LIMIT); }
            pub fn has(e: Env) -> bool { e.storage().instance().has(&LIMIT) }
            pub fn ready(e: Env) { e.storage().temporary().set(&Keys::Flag, &true); }
          }
        """
        report = extract(source)
        self.assertEqual(report["status"], "supported", report["diagnostics"])
        self.assertEqual(report["fields"]["LIMIT"]["type"], "u32")
        self.assertEqual(report["fields"]["flag"]["storage"], "temporary")
        self.assertEqual(report["endpoints"]["clear"]["writes"], ["LIMIT"])
        self.assertEqual(report["endpoints"]["has"]["reads"], ["LIMIT"])
        self.assertEqual(report["endpoints"]["get"]["output"], "Option<u32>")

    def test_ambiguous_types(self):
        src = "pub fn save(env: Env, v: u32) {env.storage().persistent().set(&Key::Value, &v);}"
        for change in (("u32", "u128"), ("persistent", "instance"), ("Key", "Other")):
            result = extract(src + src.replace("save", "update").replace(*change))
            self.assertEqual(result["status"], "blocked")
            self.assertIn("conflicting", result["diagnostics"][0])
        self.assertEqual(extract("pub fn clear(e: Env) { e.storage().instance().remove(&X); }")["status"],
                         "blocked")

    def test_unsupported_is_visible(self):
        for body in ("if flag { env.storage().instance().remove(&X); }",
                     "update(&env);", "env.storage().persistent().set(&key, &1u32);",
                     "env.storage().persistent().set(&Key::Balance(who), &1u32);",
                     "let flag = true;", "let env = env;", "oops!();",
                     "env.storage().instance().set(&KEY, &4294967296u32);"):
            with self.subTest(body=body):
                result = extract(ACCOUNTING + "pub fn other(env: Env, flag: bool) {" + body + "}")
                self.assertEqual(result["status"], "blocked")
                self.assertEqual(result["endpoints"]["other"]["status"], "blocked")
                self.assertIn("other", result["diagnostics"][0])

    def test_inventory(self):
        text = '/* pub fn fake() {} */ const NOTE: &str = r#"pub fn fake() {}"#;'
        result = extract(text + ACCOUNTING)
        self.assertEqual(len(result["endpoints"]), 4)
        self.assertEqual(extract(ACCOUNTING, ["deposit"])["status"], "supported")
        for names in (["missing"], ["deposit", "deposit"], [], "deposit"):
            self.assertEqual(extract(ACCOUNTING, names)["status"], "blocked")
        self.assertEqual(extract(ACCOUNTING + ACCOUNTING, ["initialize"])["status"], "blocked")
        self.assertEqual(extract(ACCOUNTING + "/*")["status"], "blocked")
