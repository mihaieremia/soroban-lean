"""Full-body conversion controls. Direct invocation also checks Lean replay."""
import os
from pathlib import Path
import tempfile
import unittest

from srbl_core import trait_correspondence as traits, type_compiler, codec_replay

ROOT = Path(__file__).resolve().parents[2]
FIELDS = ["active", "quantity"]
CASES = [dict(name="Book", args=["Address"]), dict(name="Totals", args=[])]


def expansion():
    return "\n".join((
        "pub struct Account { pub quantity: i128, pub active: bool }",
        *traits._templates("Account", FIELDS).values(),
        "pub enum Key { Book(Address), Totals }",
        *traits._enum_templates("Key", CASES).values(),
    ))


def others():
    statuses = [dict(name="Active", value=7), dict(name="Expired", value=9)]
    errors = [dict(name="Invalid", value=777)]
    return "\n".join((
        "pub struct Params(pub Account, pub u32);",
        *traits._tuple_templates("Params", ["0", "1"]).values(),
        "pub enum Status { Active = 7, Expired = 9 }",
        *traits._numeric_templates("Status", statuses, False).values(),
        "pub enum Problem { Invalid = 777 }",
        "impl TryFrom<soroban_sdk::InvokeError> for Problem {}",
        *traits._numeric_templates("Problem", errors, True).values(),
    ))


class TraitProjection(unittest.TestCase):
    def test_exact_impl_sets(self):
        report = traits.analyze("mod inner {" + expansion() + "}")
        self.assertEqual(report["status"], "open")
        self.assertEqual(report["source_correspondence"], "open")
        self.assertEqual(report["host_correspondence"], "open")
        self.assertEqual(report["unresolved"], [])
        self.assertEqual([r["rust_type"] for r in report["records"]], ["inner::Account", "inner::Key"])
        for row in report["records"]:
            self.assertEqual(row["status"], "matched")
            self.assertEqual(set(row["implementations"]), {"decode", "encode", "borrow"})

    def test_modified_bodies_are_not_accepted(self):
        src = expansion()
        original = traits.analyze(src)
        for before, after in (
            ("vals[1]", "vals[0]"), ("&val.active", "&val.quantity"),
            ('"quantity"', '"balance"'), ("sparse_map_unpack_to_slice", "map_unpack_to_slice"),
            ("let map:", "other(); let map:"), ("(env, *val)", "(env, &other)"),
            ("iter.len() > 1usize", "iter.len() > 2usize"),
            ("1 =>", "2 =>"), ('&"Book"', '&"Keys"'), ("Self::Totals", "Self::Book"),
        ):
            with self.subTest(before=before):
                self.assertIn(before, src)
                report = traits.analyze(src.replace(before, after, 1))
                self.assertNotEqual(report["expanded_sha256"], original["expanded_sha256"])
                self.assertEqual(len(report["records"]), 1)
                self.assertEqual(len(report["unresolved"]), 3)
                self.assertEqual(report["status"], "open")

    def test_missing_duplicate_or_unsupported(self):
        body = traits._templates("Account", FIELDS)["decode"]
        for src, n in [(expansion().replace(body, ""), 2), (expansion() + body, 4)]:
            report = traits.analyze(src)
            self.assertEqual(len(report["unresolved"]), n)
            self.assertEqual([r["rust_type"] for r in report["records"]], ["Key"])
        self.assertEqual(traits.analyze('const S: &str = r#"' + body + '"#;')["records"], [])

    def test_numeric_and_tuple_dependencies(self):
        src = expansion() + others()
        records = traits.analyze(src)["records"]
        self.assertEqual(len(records), 5)
        for before, after in (("from_contract_error(777u32)", "from_contract_error(11u32)"),
                              ("vec_unpack_to_slice", "other"), ("(&val.1)", "(&val.0)"),
                              ("9u32.into()", "7u32.into()"), ("ScErrorType::Contract", "ScErrorType::Value")):
            with self.subTest(before=before):
                changed = traits.analyze(src.replace(before, after, 1))
                self.assertEqual(len(changed["records"]), 4)
                self.assertTrue(changed["unresolved"])

    def test_plan_rejects_mismatched_expansion_or_schema(self):
        src = expansion()
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "expanded.rs"
            path.write_text(src)
            schema = type_compiler.compile_schema([], expanded=path)
            plan = traits.plan(schema, src)
            codec_replay._check_audits(plan["source"], plan["theorems"])
            self.assertEqual(len(plan["theorems"]), len(plan["model_theorems"]) + 12)
            with self.assertRaises(traits.CheckError):
                traits.plan(schema, src + " ")
            schema["types"][0]["fields"][0]["type"] = "u32"
            with self.assertRaises(traits.CheckError):
                traits.plan(schema, src)

    @unittest.skipUnless(__name__ == "__main__" or os.getenv("SRBL_E2E") == "1", "offline Lean replay")
    def test_replay(self):
        with tempfile.TemporaryDirectory() as work:
            for i, src in enumerate((expansion() + others(), expansion().replace("vals[1]", "vals[0]"))):
                result = traits.check(src, ROOT, Path(work) / str(i))
                self.assertEqual(result["status"], "open" if i else "conditional", result["diagnostics"])
                self.assertEqual(len(result["records"]), 1 if i else 5)
                for record in result["records"]:
                    self.assertEqual(record["status"], "conditional")
                    self.assertEqual(len(record["statements"]), 6 if record["kind"] in ("struct", "enum") else 2)
                    self.assertIn("codec", record)
                self.assertEqual(result["source_correspondence"], "open")
                self.assertEqual(result["host_correspondence"], "open")


if __name__ == "__main__":
    unittest.main()
