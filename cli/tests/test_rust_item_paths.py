"""Rust lexical module names, physical source paths and Charon helper names."""
from hashlib import sha256
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

from srbl_core import helper_closure, infer, source_resolution
from srbl_core.execution import binaries


class RustItemPaths(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.src = self.root / "src"
        self.src.mkdir()
        self.method = 'pub fn amount() -> u32 { 42 }'
        self.body = '#[contractimpl] impl Plan { ' + self.method + ' }'

    def write(self, name, text):
        path = self.src / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)

    def locate(self, name="amount"):
        abi = dict(name=name, inputs=[], outputs=["u32"])
        project = dict(project=dict(source="src/lib.rs"), endpoints=[dict(name=name, abi=abi)])
        scan = dict(workspace=self.root, packages=dict(p=project))
        return source_resolution.resolve(scan)["p::" + name]

    def test_inline_path_in_non_mod_file_keeps_lexical_namespace(self):
        self.write("lib.rs", "mod api;")
        self.write("api.rs", '#[path=r#"actual"#] mod facade { mod r#type; }')
        self.write("actual/type.rs", self.body)
        self.write("api/facade/type.rs", self.body.replace("42", "99"))
        self.write("api/actual/type.rs", self.body.replace("42", "100"))
        row = self.locate()
        self.assertEqual(row["module"], "p::api::facade::type")
        self.assertEqual(row["file"], "src/actual/type.rs")
        self.assertEqual(row["method"], self.method)

    def test_nested_inline_path_and_file_override(self):
        self.write("lib.rs", "mod api;")
        self.write("api.rs", 'mod outer { #[path="actual"] mod facade {'
                             ' #[path="leaf.rs"] mod ops; } }')
        self.write("api/outer/actual/leaf.rs", self.body)
        row = self.locate()
        self.assertEqual(row["module"], "p::api::outer::facade::ops")
        self.assertEqual(row["file"], "src/api/outer/actual/leaf.rs")

    def test_bad_path_does_not_fall_back_to_logical_name(self):
        self.write("facade/ops.rs", self.body)
        for attr in ('#[path="unknown"]', '#[path="/tmp"]', '#[path="one"] #[path="two"]',
                     '#[path=concat!("one","two")]'):
            with self.subTest(attr=attr):
                self.write("lib.rs", attr + " mod facade { mod ops; }")
                self.assertEqual(self.locate()["status"], "open")

    def test_raw_declaration_keeps_source_and_digest(self):
        method = self.method.replace("amount", "r#type")
        self.write("lib.rs", self.body.replace(self.method, method))
        row = self.locate("type")
        self.assertEqual(row["method"], method)
        self.assertEqual(row["method_sha256"], sha256(method.encode()).hexdigest())
        self.assertTrue(helper_closure._definition(method, "type"))
        for replacement in ("r#other", "r #type", "r#typeé", 'r#"type"#'):
            self.assertFalse(helper_closure._definition(method.replace("r#type", replacement), "type"))

    def test_inference_accepts_only_item_names(self):
        source = "pub fn /* quote */ r#type(e:Env, x:u32, y:u32)->u32 { x + y }"
        self.assertEqual(infer.method_parser(source, "type").method(), {"operation": "add"})
        with self.assertRaises(infer._Unsupported):
            infer.method_parser("pub r#fn type(e:Env, x:u32, y:u32)->u32 { x + y }", "type")
        with self.assertRaises(infer._Unsupported):
            infer.method_parser(source + source.replace("r#type", "type"), "type")

    @unittest.skipUnless(os.environ.get("SRBL_E2E") == "1", "requires pinned Charon and Cargo")
    def test_native_transitive_trait_helper(self):
        (self.root / "Cargo.toml").write_text(
            '[workspace]\n[package]\nname="p"\nversion="0.1.0"\nedition="2021"\n')
        self.write("lib.rs", """#![no_std]
#[path="actual"] pub mod facade { pub mod ops; }
pub mod __cap { pub fn invoke_raw(n:u32) -> u32 { super::Plan::cap(n) } }
pub struct Plan;
impl Plan {
  pub fn cap(n: u32) -> u32 { <Plan as facade::ops::Quote>::price(n) }
}
""")
        self.write("actual/ops.rs", """pub trait Quote { fn price(n:u32)->u32; }
impl Quote for crate::Plan {
 fn price(n:u32) -> u32 { r#type(n) }
}
fn r#type(n:u32) -> u32 { n + 1 }
""")
        llbc = self.root / "scan/native/contract.llbc"
        llbc.parent.mkdir(parents=True)
        flags = ["cargo", "--preset=aeneas", "--dest-file", str(llbc)]
        subprocess.run([binaries()[0], *flags], cwd=self.root, timeout=120, check=True,
                       env=dict(os.environ, CARGO_NET_OFFLINE="true"))
        attempt = dict(mode="native", flags=dict(charon=flags),
                       stages=[dict(stage="charon", status="passed")],
                       artifacts={"contract.llbc": sha256(llbc.read_bytes()).hexdigest()})
        origin = dict(path="p::cap", file="src/lib.rs", line=6, local=True, body_available=True)
        project = dict(endpoints=[dict(name="cap", generated_roots=[origin])], attempts=[attempt],
                       wasm=dict(path=str(self.root / "scan/p.wasm")))
        row = helper_closure.resolve(dict(workspace=str(self.root), packages=dict(p=project)))["p::cap"]
        self.assertEqual(row["status"], "complete", row["unresolved"])
        first, second = row["helpers"]
        self.assertEqual(first["path"], "p::facade::ops::price")
        self.assertEqual(second["called_by"], [first["path"]])
        self.assertEqual(second["path"], "p::facade::ops::type")
        self.assertEqual(second["file"], "src/actual/ops.rs")
        self.assertEqual(second["source"], "fn r#type(n:u32) -> u32 { n + 1 }")
