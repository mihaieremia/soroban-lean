"""Portable controls plus an optional real rustdoc/THIR inventory replay."""
import os
from pathlib import Path
import tempfile
import unittest

from srbl_core import sdk_inventory as sdk
from srbl_core.execution import CheckError


class SdkInventory(unittest.TestCase):
    def test_inactive_private_generated_and_changed(self):
        with tempfile.TemporaryDirectory() as work:
            crate = Path(work) / "soroban-sdk-30.0.0"
            macros = Path(work) / "soroban-sdk-macros-30.0.0"
            for root in (crate, macros):
                (root / "src").mkdir(parents=True)
            (crate / "Cargo.toml").write_text('[package]\nname="soroban-sdk"\nversion="30.0.0"\n'
                                              '[features]\nalloc=[]\nhazmat-crypto=[]\n')
            code = '''
#![no_std]
pub use helpers::{A,B};
#[cfg(target_family = "wasm")]
impl<K, V> Map<K, V> {
    pub fn set(&mut self, k: K, v: V) {
        // env.map_del()
        let _ = "env.map_get()";
        self.obj = self.env.map_put(self.obj, k, v);
    }
    fn helper(&self) { self.env.map_has::<K>(k); }
}
impl<T> TryFromVal<Env, Val> for Map<T> {
    fn try_from_val() {}
}
'''
            src = crate / "src/lib.rs"
            src.write_text(code)
            macro = macros / "src/lib.rs"
            macro.write_text("#[proc_macro_attribute] pub fn contracttype() {}")
            doc = sdk.inventory(crate)
            self.assertEqual(doc["features"], ["alloc", "hazmat-crypto"])
            rows = {r["symbol"]: r for r in doc["symbols"]}
            setter = rows["soroban_sdk::Map::set"]
            self.assertEqual(setter["host_dependencies"], ["map_put"])
            self.assertEqual(setter["cfg"], ['#[cfg(target_family = "wasm")]'])
            self.assertEqual(rows["soroban_sdk::Map::helper"]["host_dependencies"], ["map_has"])
            self.assertIn("soroban_sdk::<Map as TryFromVal>::try_from_val", rows)
            self.assertEqual(rows["soroban_sdk_macros::contracttype"]["kind"], "proc_macro")
            self.assertIn("soroban_sdk::helpers::{A,B}", rows)
            self.assertEqual(len(rows), len(doc["symbols"]))
            self.assertTrue(all(r["host_correspondence"] == "open" for r in rows.values()))
            self.assertEqual(doc, sdk.inventory(crate))
            macro.write_text("#[proc_macro_attribute] pub fn contracttype() { changed() }")
            self.assertNotEqual(doc["source_sha256"], sdk.inventory(crate)["source_sha256"])
            src.write_text("impl Broken {")
            self.assertIn("unparsed source sdk/src/lib.rs", sdk.inventory(crate)["diagnostics"])

    def test_thir_cycle_closure_opaque_and_span_ambiguity(self):
        def body(name, *calls):
            return (f"DefId(0:1 ~ soroban_sdk[ab]::{name}):\nThir {{\n"
                    "span: /sdk/src/sdk.rs:5:4: 6:2 (#0),\n"
                    + "".join("kind: Call {\n ty: FnDef(\n DefId(1:4 ~ " + fn + "),\n"
                              "),\n},\n" for fn in calls)
                    + "kind: Call { ty: FnPtr },\n}\n")

        source = body("a", "soroban_sdk[ab]::b") + body("b", "soroban_sdk[ab]::a", "other::map_del")
        source += body("b::{closure#1}", "soroban_env_common[123]::env::Env::map_put")
        graph = sdk._graph(source, Path("/sdk"), {"map_put", "map_del"})
        self.assertEqual(graph["soroban_sdk[ab]::b"]["external_or_opaque"], ["other::map_del"])
        self.assertEqual(graph["soroban_sdk[ab]::b"]["unresolved_calls"], 1)
        item = dict(kind="function", path="soroban_sdk::a", sha256="a",
                    location=dict(file="src/sdk.rs", start=[4, 1], end=[6, 2]))
        rows = sdk._link([item, dict(item, path="missing")], graph)
        self.assertEqual(rows[0]["host_dependencies"], ["map_put"])
        self.assertEqual(rows[0]["disposition"], "candidate")
        self.assertEqual(rows[1]["disposition"], "unresolved")
        graph = sdk._graph(source + body("another::a"), Path("/sdk"), {"map_put"})
        self.assertEqual(sdk._link([item], graph)[0]["disposition"], "ambiguous")
        for invalid in ("", source[:-3], source + source):
            with self.assertRaises(CheckError):
                sdk._graph(invalid, Path("/sdk"), set())

    def test_macro_conversion_reference_depth(self):
        def ty(name):
            return {"resolved_path": {"id": name, "args": None}}
        env, arg = ty("sdk::Env"), ty("sdk::Position")
        trait = dict(id="soroban_env_common::convert::TryFromVal", args=dict(angle_bracketed=dict(
            args=[dict(type=env), dict(type=dict(borrowed_ref=dict(type=arg, is_mutable=False)))])))
        item = dict(kind="function", path="Val::try_from_val", sha256="x",
                    impl=dict(receiver=ty("common::Val"), trait=trait))
        base = dict(location=None, direct_host_dependencies=[], calls=[], closures=[])
        nodes = {
            "by_value::try_from_val": dict(base, signature="fn(&Env, &Position) -> Result<Val, Error>"),
            "by_ref::try_from_val": dict(base, signature="fn(&Env, &&Position) -> Result<Val, Error>")}
        result, = sdk._link([item], nodes)
        self.assertEqual(result["resolution"], "nominal_conversion")
        self.assertEqual(result["bodies"], ["by_ref::try_from_val"])
        self.assertEqual(result["source_correspondence"], "open")
        nodes["duplicate::try_from_val"] = nodes["by_ref::try_from_val"]
        self.assertEqual(sdk._link([item], nodes)[0]["disposition"], "ambiguous")

    def test_signature_match_and_abstract_trait(self):
        def ty(name):
            return {"resolved_path": {"id": name, "args": None}}
        sig = dict(inputs=[["arg", {"generic": "Self"}]], output=ty("sdk::Val"))
        item = dict(kind="function", path="sdk::Position::into", sha256="x",
                    location=dict(file="src/example.rs", start=[10, 1], end=[10, 15]),
                    impl=dict(receiver=ty("sdk::Position")), definition=dict(sig=sig, has_body=True))
        base = dict(location=None, direct_host_dependencies=[], calls=[], closures=[])
        nodes = {"sdk::example::{impl#0}::into": dict(base, signature="fn(example::Position) -> sdk::Val"),
                 "sdk::example::{impl#1}::into": dict(base, signature="fn(example::Config) -> sdk::Val")}
        rows = sdk._link([item, dict(item, definition=dict(has_body=False))], nodes)
        self.assertEqual(rows[0]["resolution"], "nominal_signature")
        self.assertEqual(rows[0]["bodies"], ["sdk::example::{impl#0}::into"])
        self.assertEqual(rows[1]["disposition"], "requires_implementation")
        self.assertFalse(rows[1]["bodies"])
        self.assertEqual(sdk._link([item, item], nodes)[0]["disposition"], "ambiguous")
        self.assertEqual(sdk._shape("fn(&[u8; 32_usize], (T, U)) -> Result<u8, E>"),
                         (["&[u8; 32]", None], "Result"))
        self.assertEqual(sdk._shape("fn(&mut [u8])"), (["&mut [u8]"], None))

    def test_tuple_order_and_arity(self):
        prefix = "fn(&Env, &("
        suffix = ")) -> Result<Vec<Val>, Error>"
        self.assertEqual(sdk._conversion_body(dict(signature=prefix + "T0/#0," + suffix)),
                         ("Env", "tuple/1", "Vec<Val>"))
        self.assertEqual(sdk._conversion_body(dict(signature=prefix + "T0/#0, T1/#1" + suffix)),
                         ("Env", "tuple/2", "Vec<Val>"))
        self.assertIsNone(sdk._conversion_body(dict(signature=prefix + "T1/#1, T0/#0" + suffix)))

    def test_relink_requires_pinned_inputs(self):
        items = [dict(kind="struct", path="sdk::Position", sha256="x")]
        api = dict(items=items, target="wasm", compiler="nightly", resolved_features=[], lock_sha256="lock",
                   api_sha256=sdk._pin(items))
        pins = dict(schema="srbl-sdk-compiler-v1", graph_sha256=sdk._pin({}), target="wasm", compiler="nightly",
                    features=[], lock_sha256="lock", api_sha256=api["api_sha256"])
        typed = sdk._assemble(items, {}, pins, "30.0.0")
        self.assertEqual(sdk.relink(api, typed), typed)
        for key in ("target", "compiler", "resolved_features", "lock_sha256", "items"):
            with self.assertRaises(CheckError):
                sdk.relink(dict(api, **{key: "changed"}), typed)
        with self.assertRaises(CheckError):
            sdk.relink(api, dict(typed, nodes={"stale": {}}))

    @unittest.skipUnless(os.environ.get("SRBL_SDK_INVENTORY"), "requires offline SDK rustdoc build")
    def test_compiler_capture(self):
        result = sdk.capture(Path(os.environ["SRBL_SDK_ROOT"]), Path(os.environ["SRBL_SDK_INVENTORY"]))
        self.assertEqual(result["correspondence"], "open")
        self.assertEqual(result["pins"]["registry_sha256"], sdk._pin(result["symbols"]))
        self.assertEqual(result["pins"]["graph_sha256"], sdk._pin(result["nodes"]))
        for name, dependency in (("::Map::set", "map_put"), ("::Persistent::set", "put_contract_data")):
            row, = [r for r in result["symbols"] if r["symbol"].endswith(name)]
            self.assertEqual(row["disposition"], "candidate")
            self.assertIn(dependency, row["host_dependencies"])


if __name__ == "__main__":
    unittest.main()
