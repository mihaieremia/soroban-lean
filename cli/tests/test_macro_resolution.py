"""Compiler expansion controls use a fresh, local cdylib and no network."""
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

from srbl_core import macro_resolution as m


class MacroResolution(unittest.TestCase):
    def test_exact_module_spans(self):
        text = '''
            mod one {
                const STR: &str = "impl Fake for T { }";
                impl sdk::TryFromVal<Env, Val> for Data {
                    type Error = sdk::ConversionError;
                    fn try_from_val() { /* } */ }
                }
            }
            mod two { impl Data { fn get() -> impl Clone { 12 } } }
        '''
        one, two = m.implementations(text)
        self.assertEqual((one["trait"], one["module"]), ("TryFromVal", "one"))
        self.assertEqual(one["associated_types"], {"Error": "sdk::ConversionError"})
        self.assertEqual((two["trait"], two["module"]), (None, "two"))
        for item in one, two:
            actual = text[item["start"]:item["end"]]
            self.assertEqual(hashlib.sha256(actual.encode()).hexdigest(), item["sha256"])
            self.assertEqual(item["correspondence"], "open")
        with self.assertRaises(m.CheckError):
            m.implementations("impl T {")

    def test_typed_conversion_includes_concrete_dictionaries(self):
        info, = m.typed_conversions("""
fn <impl at src/lib.rs:3:1: 3:16>::try_from_val(_1: &Env, _2: &Val) -> Result<Record, Error> {
    scope 4 (inlined <Val as TryIntoVal<Env, i128>>::try_into_val) {
    }
}
""")
        self.assertEqual(info["calls"], ["<Val as TryIntoVal<Env, i128>>::try_into_val"])
        self.assertEqual(info["result"], "Result<Record, Error>")
        self.assertEqual(info["start"], [3, 1])
        self.assertEqual(info["correspondence"], "open")

    @unittest.skipUnless(os.environ.get("SRBL_MACRO_E2E") == "1", "offline SDK 30 integration")
    def test_sdk30(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "src").mkdir()
            (root / "Cargo.toml").write_text("""
[package]
name = "macro-check"
version = "0.1.0"
edition = "2021"
[lib]
crate-type = ["cdylib", "rlib"]
[features]
admin = []
[dependencies]
soroban-sdk = "=30.0.0"
[profile.release]
overflow-checks = true
""")
            (root / "src/lib.rs").write_text("""
#![no_std]
use soroban_sdk::{contract,contractimpl,contracttype,Env,Address};
#[contracttype]
#[derive(Clone)]
pub struct Position {
    pub owner: Address,
    pub balance: i128,
    pub rewards: i128,
    pub updated_at: u64,
    pub active: bool,
}
#[contracttype]
pub enum DataKey { Position(Address), TotalSupply, Configuration }

#[contract]
pub struct Registry;
#[contractimpl]
impl Registry {
    pub fn save(env: Env, pos: Position) {
       env.storage().persistent().set(&DataKey::Position(pos.owner.clone()), &pos)
    }
}
""")
            subprocess.run(["cargo", "generate-lockfile", "--offline"], cwd=root, check=True)
            result = m.capture(root, "macro-check", root / "proof")
            self.assertEqual(result["sdk_version"], "30.0.0")
            self.assertEqual(len(result["typed_conversions"]), 6)
            self.assertEqual(sum(r["trait"] == "TryFromVal" for r in result["implementations"]), 6)
            self.assertTrue(any("soroban-sdk-macros-30.0.0/src/derive_struct.rs" in p
                                for p in result["inputs"]))

    @unittest.skipUnless(shutil.which("cargo") and shutil.which("rustc"), "requires rustc and Cargo")
    def test_compiler_and_invalidation(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "src").mkdir()
            (root / "Cargo.toml").write_text("""
[package]
name = "macro-check"
version = "0.1.0"
edition = "2021"
[lib]
crate-type = ["cdylib", "rlib"]
[features]
admin = []
""")
            (root / "src/lib.rs").write_text("mod nested;")
            module = root / "src/nested.rs"
            module.write_text("""
macro_rules! gen {
    ($name:ident) => {
        pub struct $name;
        impl $name { pub fn field(&self) -> u32 { 3 } }
    }
}
gen!(Record);
#[cfg(feature = "admin")]
gen!(Administrator);
""")
            def capture(name, **kwargs):
                return m.capture(root, "macro-check", root / name, target="native",
                                 target_dir=root / "target", **kwargs)

            with self.assertRaises(m.CheckError):
                capture("absent")
            subprocess.run(["cargo", "generate-lockfile", "--offline"], cwd=root, check=True)
            a = capture("a")
            self.assertEqual(a, json.loads((root / "a/macro-resolution.json").read_text()))
            self.assertEqual(a, capture("again"))
            self.assertEqual(a, m.validate_capture(root / "a", a["sha256"]))
            for filename in ("expanded.rs", "typed.mir", "dependencies.txt", "macro-resolution.json"):
                evidence = root / "a" / filename
                original = evidence.read_text()
                evidence.write_text("{}")
                with self.assertRaises(m.CheckError):
                    m.validate_capture(root / "a", a["sha256"])
                evidence.write_text(original)
            self.assertIn("src/nested.rs", a["inputs"])
            self.assertEqual(len(a["implementations"]), 1)
            self.assertEqual(a["implementations"][0]["module"], "nested")
            self.assertEqual(a["source_correspondence"], "open")
            self.assertEqual(a["mir_sha256"], m.digest(root / "a/typed.mir"))
            with self.assertRaises(m.CheckError):
                capture("a")
            b = capture("b", features=["admin"])
            self.assertEqual(b["features"], ["admin"])
            self.assertEqual(len(b["implementations"]), 2)
            self.assertNotEqual(b["sha256"], a["sha256"])
            module.write_text(module.read_text().replace("{ 3 }", "{ 4 }"))
            c = capture("c")
            for key in ["sha256", "source_sha256", "expanded_sha256"]:
                self.assertNotEqual(c[key], a[key])
            # Expansion by itself succeeds even if type checking fails.
            module.write_text(module.read_text().replace("{ 4 }", "{ false }"))
            with self.assertRaises(m.CheckError):
                capture("bad")
            self.assertTrue((root / "bad/expanded.rs").exists())
            self.assertFalse((root / "bad/macro-resolution.json").exists())


if __name__ == "__main__":
    unittest.main()
