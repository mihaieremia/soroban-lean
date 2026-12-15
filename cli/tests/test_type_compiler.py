"""Contract ABI and Rust type extraction must agree or leave an explicit gap."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import type_compiler as tc
from srbl_core.execution import CheckError


def struct(name, **fields):
    return {"udt_struct_v0": {"name": name, "fields": [dict(name=k, type=t) for k, t in fields.items()]}}


def udt(name):
    return {"udt": {"name": name}}


class ContractTypes(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.crate = Path(temp.name)
        self.lib = self.crate / "lib.rs"

    def compile(self, source, spec=None, **kwargs):
        self.lib.write_text(source)
        return tc.compile_schema(spec or [], crate=self.crate, source="lib.rs", **kwargs)

    def test_source_only_types_and_nested_modules(self):
        (self.crate / "positions.rs").write_text("""
        use soroban_sdk::{contracttype as ct, Address as Owner};
        #[ct] #[derive(Clone)]
        pub struct Position { pub size: i128, pub owner: Owner, pub r#type: u32 }
        """)
        schema = self.compile("""
        mod positions;
        mod model {
            use crate::positions::Position;
            type Rows = Map<Address, Vec<Option<Position>>>;
            #[soroban_sdk::contracttype]
            enum Key { All, User(Address), Both(u32, u64), }
            #[contracttype]
            struct Book { rows: Rows, key: Key, stamp: BytesN<16> }
        }
        // #[contracttype] struct Ignored {}
        macro_rules! ghost { () => { #[contracttype] struct Ghost {} } }
        const COMMENT: &str = "#[contracttype] struct Fake {}";
        """)
        self.assertEqual(schema["diagnostics"], [])
        self.assertEqual([r["name"] for r in schema["types"]], ["Key", "Position", "Book"])
        key, pos, book = schema["types"]
        self.assertEqual(key["origins"]["rust"]["module"], "model")
        self.assertEqual(pos["origins"]["rust"]["file"], "positions.rs")
        self.assertEqual([f["name"] for f in pos["fields"]], ["owner", "size", "type"])
        self.assertEqual(pos["fields"][0]["type"], "Address")
        self.assertEqual(book["dependencies"], ["Key", "Position"])
        self.assertEqual(book["fields"][1]["type"], tc.parse_type("Map<Address, Vec<Option<Position>>>"))
        self.assertEqual(key["variants"][2]["args"], ["u32", "u64"])
        self.assertEqual(book["correspondence"], "open")
        self.assertEqual(set(schema["sources"]), {"lib.rs", "positions.rs"})

    def test_abi_and_source_layouts(self):
        spec = [
            {"udt_union_v0": {"name": "Key", "cases": [{"void_v0": {"name": "All"}},
                {"tuple_v0": {"name": "User", "type": ["address"]}}]}},
            {"udt_enum_v0": {"name": "Status", "cases": [{"name": "OK", "value": 2}]}},
            {"udt_error_enum_v0": {"name": "Error", "cases": [{"name": "Err", "value": 9}]}},
            struct("Params", **{"0": udt("Key"), "1": {"bytes_n": {"n": 4}}}),
            struct("Book", keys={"map": {"key_type": udt("Key"),
                           "value_type": {"vec": {"element_type": udt("Params")}}}},
                   ok={"option": {"value_type": udt("Status")}}),
            {"function_v0": {"name": "check", "inputs": [{"name": "book", "type": udt("Book")}],
                "outputs": [{"result": {"ok_type": {"tuple": {"value_types": ["u32", "error"]}},
                                        "error_type": udt("Error")}}]}},
        ]
        schema = self.compile("""
        #[contracttype] enum Key { All, User(Address) }
        #[contracttype] enum Status { OK = 0x02 }
        #[contracterror] enum Error { Err = 9u32 }
        #[contracttype] struct Params(pub Key, pub BytesN<4>);
        #[contracttype] struct Book {ok:Option<Status>, keys:Map<Key,Vec<Params>>}
        """, spec)
        self.assertEqual(schema["diagnostics"], [])
        self.assertEqual(schema["functions"][0]["outputs"], [tc.parse_type(
            "Result<(u32,soroban_sdk::Error),Error>")])
        self.assertEqual(len(schema["types"]), 5)
        for decl in schema["types"]:
            self.assertEqual(set(decl["origins"]), {"abi", "rust"})

    def test_qualified_paths_preserved_and_collisions_are_open(self):
        spec = [struct("::demo::models::User", id="u32"),
                struct("::demo::Profile", user=udt("::demo::models::User"))]
        schema = self.compile("#[contracttype] struct Profile { user: models::User }", spec)
        self.assertEqual(schema["diagnostics"], [])
        self.assertEqual(schema["types"][0]["origins"]["abi"]["path"], "::demo::models::User")
        self.assertEqual(schema["types"][1]["dependencies"], ["User"])
        spec.append(struct("::other::House", owner=udt("::other::User")))
        ambiguous = tc.compile_schema(spec)
        self.assertEqual(ambiguous["types"], [])
        self.assertIn("distinct ABI paths", " ".join(ambiguous["diagnostics"]))

    def test_expanded_types_and_disagreement(self):
        expanded = self.crate / "expanded.rs"
        expanded.write_text("""
        mod inner {
            pub struct Entry { pub value: i128 }
            impl soroban_sdk::TryFromVal<soroban_sdk::Env, soroban_sdk::Val> for Entry {}
            pub struct Ignored;
        }
        """)
        self.assertEqual(tc.expanded_types(expanded.read_text())["types"][0]["module"], "inner")
        schema = self.compile("mod inner { #[contracttype] struct Entry { value: i128 } }",
                              [struct("Entry", value="u128"), struct("Container", item=udt("Entry"))],
                              expanded=expanded)
        self.assertEqual(schema["types"], [])
        self.assertIn("Entry: conflicting", " ".join(schema["diagnostics"]))
        self.assertIn("Container: unresolved", " ".join(schema["diagnostics"]))
        self.assertIn("no expanded conversion", " ".join(schema["diagnostics"]))

    def test_open_unsupported_declarations(self):
        schema = self.compile("""
            #[contracttype] enum A { First(B) }
            #[contracttype] enum B { Second(A) }
            #[contracttype] enum C { Third(missing::Other) }
            #[contracttype] struct Conditional { #[cfg(feature="a")] x: u32 }
            #[contracttype] struct Unsupported<T> { value: T }
            #[contracttype] struct Duplicate { x: u32 }
            #[contracttype] struct Duplicate { y: u32 }
        """, [{"unknown_kind": {"name": "Extra"}}])
        self.assertEqual(schema["types"], [])
        for name in ("A:", "B:", "C:", "Conditional:", "Unsupported:", "Duplicate:", "unknown_kind"):
            self.assertIn(name, " ".join(schema["diagnostics"]))

    def test_preserve_event_layout_without_codec_credit(self):
        schema = tc.compile_schema([{"event_v0": dict(name="Paid", data_format="single_value",
            prefix_topics=["paid"], params=[dict(name="who", location="topic_list", type="address"),
                                           dict(name="amount", location="data", type="i128")])}])
        self.assertEqual(schema["events"][0]["params"][0]["type"], "Address")
        self.assertEqual(schema["events"][0]["correspondence"], "open")
        self.assertIn("event topic and data", schema["diagnostics"][0])

    def test_type_grammar(self):
        self.assertEqual(tc.parse_type("(u32,)"), {"kind": "Tuple", "args": ["u32"]})
        self.assertEqual(tc.parse_type("()"), "()")
        self.assertEqual(tc.parse_type("[u8; 3]"), {"kind": "Array", "args": ["u8"], "size": 3})
        self.assertEqual(tc.parse_type("::soroban_sdk::BytesN<32>"), {"kind": "BytesN", "args": [], "size": 32})
        for malformed in ("Map<u32>", "Vec<u32,u32>", "Vec<T", "BytesN<4294967296>", "(,)", "&T"):
            with self.subTest(malformed=malformed), self.assertRaises(CheckError):
                tc.parse_type(malformed)

    def test_pin_wasm_and_detect_drift(self):
        wasm = self.crate / "test.wasm"
        wasm.write_bytes(b"fixture")
        with patch.object(tc, "run", return_value=json.dumps([struct("X", key="u32")])):
            schema = tc.extract(wasm)
            self.assertEqual(schema["wasm_sha256"], tc.digest(wasm))
            self.assertEqual(schema["types"][0]["name"], "X")
        with patch.object(tc, "run", side_effect=lambda *a: wasm.write_bytes(b"new")):
            with self.assertRaisesRegex(CheckError, "Wasm changed"):
                tc.extract(wasm)


if __name__ == "__main__":
    unittest.main()
