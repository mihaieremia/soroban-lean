"""Dependent type and derive-body closure controls for the SDK codec pipeline."""
import os
from pathlib import Path
import tempfile
import unittest

from srbl_core import codec_correspondence as cc, codec_generator, trait_correspondence as traits
from srbl_core import macro_resolution, type_compiler as tc
from srbl_core.execution import CheckError


class NestedCodecAliases(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.expanded = self.root / "expanded.rs"

    def compile(self, source):
        (self.root / "lib.rs").write_text(source)
        return tc.compile_schema([], crate=self.root, source="lib.rs")

    def test_generic_alias_arguments_and_renames(self):
        schema = self.compile("""
            use soroban_sdk::{Vec as Vector, Map as Table, Error as HostError};
            type Rows<K, V> = Table<K, Entries<V>>;
            type Entries<T> = Vector<Option<T>>;
            type Pair<A,B> = (B,A);
            #[contracttype] struct Position { balance: i128 }
            #[contracttype] struct Book {
                rows: Rows<Address, Pair<Position, u64>>,
                nested: Pair<Pair<u64, u32>, Result<Position,HostError>>
            }
        """)
        self.assertEqual(schema["diagnostics"], [])
        book = schema["types"][-1]
        self.assertEqual(book["dependencies"], ["Position"])
        self.assertEqual(book["fields"][0]["type"],
                         tc.parse_type("(Result<Position,soroban_sdk::Error>,(u32,u64))"))
        self.assertEqual(book["fields"][1]["type"], tc.parse_type("Map<Address,Vec<Option<(u64,Position)>>>"))
        self.assertEqual(codec_generator.plan(schema)["diagnostics"], [])

    def test_unresolved_aliases_stay_open(self):
        for definition, use, error in (
                ("type A<T> = Vec<B<T>>; type B<T> = A<T>;", "A<i128>", "recursive alias"),
                ("type A<T> = Vec<T>;", "A<u32,u64>", "wrong type argument"),
                ("type A<T: Clone> = Vec<T>;", "A<i128>", "unsupported or ambiguous"),
                ("#[cfg(feature=\"x\")] type A<T> = Vec<T>;", "A<i128>", "unsupported or ambiguous"),
                ("type A<T> = (T, T);", "A<"*15 + "u32" + ">"*15, "alias budget")):
            with self.subTest(use=use):
                schema = self.compile(definition + " #[contracttype] struct Bad { x: " + use + " }")
                self.assertEqual(schema["types"], [])
                self.assertIn(error, " ".join(schema["diagnostics"]))

    @unittest.skipUnless(os.getenv("SRBL_E2E") == "1", "locked macro capture and two Lean builds")
    def test_real_sdk_alias_replay(self):
        library = Path(__file__).resolve().parents[2]
        fixture = library / "experiments/strict"
        crate = self.root / "contract"
        (crate / "src").mkdir(parents=True)
        for src, dst in (("contract.lock", "Cargo.lock"), ("Contract.toml", "Cargo.toml")):
            (crate / dst).write_bytes((fixture / src).read_bytes())
        (crate / "src/lib.rs").write_text("""#![no_std]
use soroban_sdk::{contracttype,contract,contractimpl,Address,Map,Vec};
type Entries<T> = Vec<Option<T>>;
type Rows<K,V> = Map<K, Entries<V>>;
#[contracttype]
#[derive(Clone)]
pub struct Position { pub balance: i128 }
#[contracttype]
#[derive(Clone)]
pub struct Registry { pub rows: Rows<Address, Position> }
#[contract]
pub struct Contract;
#[contractimpl]
impl Contract { pub fn version() -> u32 { 1 } }
""")
        capture = self.root / "capture"
        macro = macro_resolution.capture(crate, "strict-registry", capture)
        expansion = capture / "expanded.rs"
        schema = tc.compile_schema([], crate=crate, source="src/lib.rs", expanded=expansion)
        receipt = cc.replay(schema, expansion.read_text(), library, self.root / "proof", macro=macro)
        self.assertEqual(receipt["status"], "conditional")
        self.assertEqual(receipt["source_correspondence"], "open")
        self.assertEqual(receipt["host_correspondence"], "open")
        self.assertEqual(len(receipt["statements"]), 40)
        records = {r["rust_type"]: r for r in receipt["records"]}
        self.assertTrue(records["Registry"]["nested_conversions"]["Position"])
        self.assertEqual([r["typed_signatures"] for r in records.values()], ["matched", "matched"])

    def test_nested_derive_closure(self):
        source = "\n".join((
            "type Slots<T> = Vec<Option<T>>;",
            "type Rows<A, B> = Map<A, Slots<B>>;",
            "pub struct Envelope { pub registry: Registry }",
            *traits._templates("Envelope", ["registry"]).values(),
            "pub struct Registry { pub rows: Rows<Address, Position> }",
            *traits._templates("Registry", ["rows"]).values(),
            "pub struct Position { pub balance: i128 }",
            *traits._templates("Position", ["balance"]).values(),
        ))

        def plan(text):
            self.expanded.write_text(text)
            schema = tc.compile_schema([], expanded=self.expanded)
            return schema, cc.plan(schema, text)

        schema, complete = plan(source)
        self.assertEqual(complete["diagnostics"], [])
        envelope, registry, leaf = complete["records"]
        self.assertTrue(registry["nested_conversions"]["Position"])
        self.assertTrue(envelope["nested_conversions"]["Registry"])
        leaf["typed_signatures"] = "open"
        self.assertEqual(len(cc._nested(complete["records"], schema)), 2)
        self.assertIsNone(envelope["nested_conversions"]["Registry"])
        self.assertIsNone(registry["nested_conversions"]["Position"])
        schema["types"][-1]["dependencies"] = []
        with self.assertRaisesRegex(CheckError, "nested conversion dependencies"):
            cc.plan(schema, source)
        _, altered = plan(source.replace("&val.balance", "&val.other"))
        self.assertTrue(altered["unresolved"])
        self.assertEqual(len(altered["records"]), 2)
        for record in altered["records"]:
            self.assertIn(None, record["nested_conversions"].values())


if __name__ == "__main__":
    unittest.main()
