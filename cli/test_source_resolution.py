"""Portable controls for ABI-directed local method inventory."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from srbl_core import infer, source_resolution


class SourceResolution(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name) / "workspace"
        self.src = self.root / "vault/src"
        self.src.mkdir(parents=True)
        self.project = {"project": {"source": "vault/src/lib.rs", "contract": "vault/Cargo.toml"},
                        "endpoints": []}
        self.scan = {"workspace": str(self.root), "packages": {"test-vault": self.project}}

    def write(self, name, contents):
        path = self.src / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(contents.encode())
        return path

    def endpoint(self, name, inputs=(), file=None, line=1):
        ep = dict(name=name, abi=dict(name=name, inputs=[dict(name=i, type="u32") for i in inputs],
                                     outputs=["u32"]))
        if file:
            ep["generated_roots"] = [dict(local=True, body_available=True, path="test_vault::api::" + name,
                                          file="vault/src/" + file, line=line)]
        self.project["endpoints"].append(ep)
        return ep

    def row(self, name="amount"):
        return source_resolution.resolve(self.scan)["test-vault::" + name]

    def test_module_graph_and_trait_body(self):
        self.write("lib.rs", "#![no_std]\npub(crate) mod api; #[cfg(test)] mod mocks;")
        self.write("api/mod.rs", "pub mod policy;")
        method = "fn amount(e: Env, x: u32, y: u32) -> u32 {\r\n x + y\r\n}"
        path = self.write("api/policy.rs", "trait Display { fn amount(); }\r\n"
                          "#[soroban_sdk::contractimpl]\r\nimpl api::Display for Vault {\r\n    "
                          + method + "\r\n}")
        self.write("orphan.rs", "#[contractimpl] impl Fake { pub fn amount(x:u32, y:u32)->u32 { 0 } }")
        self.endpoint("amount", ["x", "y"])
        row = self.row()
        self.assertEqual(row["module"], "test_vault::api::policy")
        self.assertTrue(row["trait_impl"])
        self.assertEqual((row["line"], row["end_line"]), (4, 6))
        self.assertEqual(row["source"], "\n" * 3 + "pub " + method)
        self.assertEqual(row["method"], method)
        self.assertEqual(row["source_sha256"], sha256(path.read_bytes()).hexdigest())
        self.assertEqual(row["method_sha256"], sha256(method.encode()).hexdigest())
        self.assertEqual(infer.method_parser(row["source"], "amount").method(), {"operation": "add"})
        receipt = source_resolution.receipt(row)
        self.assertNotIn("source", receipt)
        self.assertNotIn("method", receipt)
        self.assertIn("method_sha256", receipt)

    def test_qualified_macro_inline_and_path(self):
        self.write("lib.rs", '#[path="nested/ledger.rs"] pub mod api;')
        self.write("nested/ledger.rs", '''
        const BAIT: &str = r###"#[contractimpl] impl Foo { pub fn amount(){} }"###;
        /* #[contractimpl] impl NotReal { pub fn amount(){} } */
        macro_rules! shadow { () => { #[contractimpl] impl B { pub fn amount(){} } } }
        pub mod money {
            #[contractimpl]
            impl Ledger {
                pub fn amount(e: soroban_sdk::Env, k: Vec<(Address, u32)>,) -> u32 {
                    if true { 1 } else { 2 }
                }
            }
        }
        ''')
        self.endpoint("amount", ["k"])
        row = self.row()
        self.assertEqual(row["module"], "test_vault::api::money")
        self.assertEqual(row["file"], "vault/src/nested/ledger.rs")
        self.assertEqual(row["evidence"], "contractimpl")
        self.assertFalse(row["trait_impl"])

    def test_charon_disambiguation_and_inconsistent_abi(self):
        self.write("lib.rs", "mod api;")
        self.write("api.rs", "#[contractimpl] impl A { pub fn amount(e:Env)->u32 { 1 } }\n"
                   "#[contractimpl] impl B { pub fn amount(e:Env)->u32 { 2 } }")
        ep = self.endpoint("amount")
        self.assertEqual(self.row()["status"], "open")
        self.project["endpoints"].clear()
        ep = self.endpoint("amount", file="api.rs", line=2)
        row = self.row()
        self.assertEqual(row["evidence"], "charon")
        self.assertTrue(row["method"].endswith("{ 2 }"))
        ep["abi"]["inputs"].append({"name": "extra", "type": "u32"})
        self.assertEqual(self.row()["status"], "open")
        ep["abi"]["inputs"].clear()
        for change in (dict(line=99), dict(local=False), dict(body_available=False),
                       dict(path="other::api::amount"), dict(path="test_vault::other")):
            before = deepcopy(ep["generated_roots"])
            ep["generated_roots"][0].update(change)
            self.assertEqual(self.row()["status"], "open")
            ep["generated_roots"] = before
        ep["generated_roots"].append(ep["generated_roots"][0])
        self.assertEqual(self.row()["status"], "open")

    def test_macro_invocation_is_visible_without_claiming_an_expansion(self):
        self.write("lib.rs", "mod api;")
        self.write("api.rs", "make_contract!(amount, {pub fn amount() -> u32 {0}});")
        self.endpoint("amount", file="api.rs")
        row = self.row()
        self.assertEqual((row["status"], row["evidence"]), ("open", "macro"))
        self.assertIn("macro_sha256", row)
        self.assertNotIn("method", row)

    def test_skip_trait_declarations_and_non_contractimpl(self):
        self.write("lib.rs", '''
          #[contractclient] trait Api { fn amount() -> u32; }
          impl Helper { pub fn amount() -> u32 {0} }
          #[cfg(test)] #[contractimpl] impl Fake { pub fn amount() -> u32 {0} }
        ''')
        self.endpoint("amount")
        self.assertEqual(self.row()["status"], "open")

    def test_no_outside_source_or_symlink(self):
        self.write("lib.rs", "mod api;")
        path = self.write("../../other.rs", "#[contractimpl] impl Fake { pub fn amount() -> u32 { 1 } }")
        (self.src / "api.rs").symlink_to(path.resolve())
        ep = self.endpoint("amount")
        self.assertEqual(self.row()["status"], "open")
        self.project["endpoints"].clear()
        ep = self.endpoint("amount", file="api.rs")
        self.assertEqual(self.row()["status"], "open")
        ep["generated_roots"][0]["file"] = "other.rs"
        self.assertEqual(self.row()["status"], "open")

    def test_incomplete_graph_and_ambiguous_modules(self):
        self.write("lib.rs", "mod api;")
        self.endpoint("amount")
        self.assertEqual(self.row()["status"], "open")
        valid = "#[contractimpl] impl C { pub fn amount() -> u32 {1} }"
        self.write("api.rs", valid)
        self.write("api/mod.rs", valid)
        self.assertEqual(self.row()["status"], "open")
        self.write("lib.rs", '#[path="lib.rs"] mod recursive;')
        self.assertEqual(self.row()["status"], "open")

    def test_explicit_macro_alias_and_abi_shape(self):
        for use in ("use soroban_sdk::contractimpl as expose;",
                    "use soroban_sdk::{Address, contractimpl as expose, Env};"):
            self.write("lib.rs", use + "\n#[expose] impl Vault { pub fn amount(e:Env, k:u32) -> u32 { k } }")
            self.project["endpoints"].clear()
            ep = self.endpoint("amount", ["k"])
            self.assertEqual(self.row()["status"], "resolved")
            ep["abi"]["outputs"] = []
            self.assertEqual(self.row()["status"], "open")
            ep["abi"]["outputs"] = ["u32"]
            ep["abi"]["inputs"][0]["type"] = "bool"
            self.assertEqual(self.row()["status"], "open")

    def test_literal_include_and_raw_path(self):
        self.write("lib.rs", '#[path=r#"nested/mod.rs"#] mod api;')
        self.write("nested/mod.rs", 'include!("../contract.rs");')
        self.write("contract.rs", '#[contractimpl] impl C { pub fn amount() -> u32 {1} }')
        self.endpoint("amount")
        row = self.row()
        self.assertEqual(row["file"], "vault/src/contract.rs")
        self.assertEqual(row["module"], "test_vault::api")
        self.write("nested/mod.rs", 'include!(concat!(env!("OUT_DIR"), "/contract.rs"));')
        self.assertEqual(self.row()["status"], "open")
