"""Pass-through value types, keyed key aliases, ABI shapes and effect-free endpoints."""
import shutil
import tempfile
import unittest
from pathlib import Path

from srbl_core import source_resolution, state_candidates, storage_effects, storage_helpers
from test_record_drafts import closure

HEAD = """#![no_std]
use soroban_sdk::{contract, contractimpl, contracttype, BytesN, Env, Vec};

#[contracttype]
#[derive(Clone)]
pub struct Config {
    pub owner: Address,
    pub active: bool,
}

#[contracttype]
pub enum DataKey {
    Config(u64),
    Hash,
    Owners,
}

#[contract]
pub struct C;

#[contractimpl]
impl C {
"""


def analyze(body, name, inputs, outputs, graph=True):
    text = HEAD + body + "\n}\n"
    ep = dict(name=name, abi=dict(name=name, outputs=outputs, inputs=inputs))
    package = dict(status="discovered", endpoints=[ep], project=dict(source="lib.rs"))
    root = tempfile.mkdtemp()
    try:
        Path(root, "lib.rs").write_text(text)
        scan = dict(workspace=root, status="completed", packages=dict(p=package))
        resolved = source_resolution.resolve(scan)
        closures = {f"p::{name}": closure(text, root=f"p::{name}")} if graph else {}
        rows, coverage = state_candidates.analyze(scan, resolved, closures)
        return rows, coverage[f"p::{name}"]
    finally:
        shutil.rmtree(root)


U64 = dict(name="id", type="u64")
CONFIG = {"udt": {"name": "Config"}}


class ValueTypes(unittest.TestCase):
    def test_keyed_alias_and_option_struct_output(self):
        rows, detail = analyze("""
    pub fn config(env: Env, id: u64) -> Option<Config> {
        let key = DataKey::Config(id);
        let v: Option<Config> = env.storage().persistent().get(&key);
        v
    }""", "config", [U64], [{"option": {"value_type": CONFIG}}])
        # Extracted and ABI-checked; a struct read has no numeric update to draft.
        self.assertEqual(detail["status"], "no_supported_update", detail.get("diagnostics"))
        self.assertEqual(rows, [])

    def test_wrong_abi_shape_stays_mismatched(self):
        _, detail = analyze("""
    pub fn config(env: Env, id: u64) -> Option<Config> {
        let key = DataKey::Config(id);
        let v: Option<Config> = env.storage().persistent().get(&key);
        v
    }""", "config", [U64], [CONFIG])
        self.assertEqual(detail["status"], "unsupported_or_mismatched_signature")

    def test_bytes_and_vec_inputs_type_fields_but_never_compute(self):
        text = HEAD + """
    pub fn set_hash(env: &Env, hash: BytesN<32>) {
        env.storage().instance().set(&DataKey::Hash, &hash);
    }
    pub fn grow(env: Env, owners: Vec<Address>) {
        env.storage().instance().set(&DataKey::Owners, &(owners + 1));
    }
}
"""
        helpers = storage_helpers.Helpers(closure(text, root="p::set_hash"))
        cursor_text = "pub fn set_hash" + text.split("pub fn set_hash")[1].split("pub fn grow")[0]
        ok = storage_effects.extract(cursor_text, ["set_hash"], address_keys=True, helpers=helpers)
        self.assertEqual(ok["status"], "supported", ok["diagnostics"])
        self.assertEqual(ok["fields"]["hash"]["type"], "BytesN<32>")
        grow = "pub fn grow" + text.split("pub fn grow")[1].rsplit("}", 1)[0]
        bad = storage_effects.extract(grow, ["grow"], address_keys=True, helpers=helpers)
        self.assertEqual(bad["status"], "blocked")

    def test_base_subset_unchanged(self):
        base = storage_effects.extract("pub fn f(env: &Env, h: BytesN<32>) { }", ["f"], address_keys=True)
        self.assertEqual(base["status"], "blocked")

    def test_result_output_is_named(self):
        text = HEAD + """
    pub fn f(env: Env) -> Result<u64, Error> {
        Ok(1)
    }
}
"""
        helpers = storage_helpers.Helpers(closure(text, root="p::f"))
        r = storage_effects.extract("pub fn f(env: Env) -> Result<u64, Error> { Ok(1) }", ["f"],
                                    address_keys=True, helpers=helpers)
        # Only the success path that helper expansion produces is extracted (test_result_outputs).
        self.assertIn("f: Result<T, E> bodies are extracted on the Ok path after helper expansion", r["diagnostics"])

    def test_abi_shapes(self):
        self.assertEqual(storage_effects.abi_shape("Vec<Address>"), {"vec": {"element_type": "address"}})
        self.assertEqual(storage_effects.abi_shape("BytesN<32>"), {"bytes_n": {"n": 32}})
        self.assertEqual(storage_effects.abi_shape("Option<Config>"), {"option": {"value_type": CONFIG}})
        self.assertIsNone(storage_effects.abi_shape("Result<u64,Error>"))


class EffectFree(unittest.TestCase):
    def test_constant_view_is_no_storage_effects(self):
        _, detail = analyze("""
    pub fn decimals(env: Env) -> u32 {
        DECIMALS
    }""", "decimals", [], ["u32"])
        self.assertEqual(detail["status"], "no_supported_update")
        self.assertEqual(detail["diagnostics"], [state_candidates.NO_STORAGE_EFFECTS])

    def test_opaque_call_is_not_effect_free(self):
        _, detail = analyze("""
    pub fn init(env: Env, admin: Address) {
        ownable::set_owner(&env, &admin);
    }""", "init", [dict(name="admin", type="address")], [])
        self.assertEqual(detail["status"], "unsupported_effects")

    def test_stopped_parse_is_not_effect_free(self):
        _, detail = analyze("""
    pub fn f(env: Env) -> u32 {
        renew_then!(env, 1)
    }""", "f", [], ["u32"])
        self.assertEqual(detail["status"], "unsupported_effects")


if __name__ == "__main__":
    unittest.main()
