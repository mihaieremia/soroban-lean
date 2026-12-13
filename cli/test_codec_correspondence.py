"""Cross-check expanded trait projections against generated, typed contract codecs."""
from copy import deepcopy
import hashlib
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import codec_correspondence as c, codec_replay, macro_resolution, trait_correspondence, type_compiler
from srbl_core.execution import CheckError, digest


ROOT = Path(__file__).resolve().parents[1]


class CodecCorrespondence(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.work = Path(temp.name)
        self.source = "pub struct Account { pub quantity: i128, pub active: bool }\n" + "\n".join(
            trait_correspondence._templates("Account", ["active", "quantity"]).values())
        self.schema = self.extract(self.source)
        self.out = self.work / "checked"

    def extract(self, src):
        path = self.work / "expanded.rs"
        path.write_text(src)
        return type_compiler.compile_schema([], expanded=path)

    def test_links_the_actual_declarations(self):
        plan = c.plan(self.schema, self.source)
        record, = plan["records"]
        self.assertIn(record["codec"], plan["source"])
        self.assertIn("TraitProjection.Record0.concrete_encode", plan["theorems"])
        self.assertIn("TraitProjection.Record0.concrete_decode", plan["theorems"])
        self.assertEqual(len(record["theorems"]), 8)
        self.assertEqual(len(plan["theorems"]), len(plan["model_theorems"]) + 8)
        self.assertEqual(plan["diagnostics"], [])
        codec_replay._check_audits(plan["source"], plan["theorems"])

    def test_stale_expansion_or_type_substitution(self):
        with self.assertRaisesRegex(CheckError, "different expansion"):
            c.plan(self.schema, self.source + " ")
        for key in ("field", "module", "origin"):
            changed = deepcopy(self.schema)
            decl = changed["types"][0]
            if key == "field":
                decl["fields"][1]["type"] = "u128"
            elif key == "module":
                decl["origins"]["expanded"]["module"] = "other"
            else:
                decl["origins"]["expanded"]["sha256"] = "0"*64
            with self.assertRaisesRegex(CheckError, "expanded type"):
                c.plan(changed, self.source)

    def test_missing_conversion_remains_open(self):
        src = self.source.replace("vals[1]", "vals[0]")
        schema = self.extract(src)
        plan = c.plan(schema, src)
        self.assertEqual(len(plan["unresolved"]), 3)
        self.assertEqual(plan["records"], [])
        self.assertTrue(any("unresolved" in row for row in plan["diagnostics"]))

    def test_exact_typed_link_or_open(self):
        val = "soroban_sdk::Val"
        typed = [dict(method="try_from_val", file="src/lib.rs", start=[1, 1], end=[1, 16],
                      arguments=f"_1: &Env, _2: &{arg}", result=f"core::result::Result<{ret}, ConversionError>",
                      sha256=hashlib.sha256(arg.encode()).hexdigest(), correspondence="open")
                 for arg, ret in ((val, "Account"), ("Account", val), ("&Account", val))]

        def link(rows, *, stale=False):
            records = c.plan(self.schema, self.source)["records"]
            receipt = dict(status="captured", expanded_sha256=self.schema["expanded_sha256"],
                           typed_conversions=rows, implementations=macro_resolution.implementations(self.source))
            receipt["sha256"] = macro_resolution.fingerprint(receipt)
            if stale:
                receipt["typed_conversions"] = []
            diagnostics = c._link_mir(records, self.source, receipt)
            return records[0], diagnostics

        record, diagnostics = link(typed)
        self.assertEqual(diagnostics, [])
        self.assertEqual(record["typed_signatures"], "matched")
        self.assertEqual(record["typed_conversions"]["encode"]["correspondence"], "open")
        for rows in (typed[:2], [*typed, typed[0]], [*typed[:2], dict(typed[-1], start=[2, 1])]):
            record, diagnostics = link(rows)
            self.assertTrue(diagnostics)
            self.assertEqual(record["typed_signatures"], "open")
        with self.assertRaisesRegex(CheckError, "compiler evidence"):
            link(typed, stale=True)

    def test_second_check_changes_dependency(self):
        plan = c.plan(self.schema, self.source)
        receipt = dict(statements={n: "a"*64 for n in plan["theorems"]}, proof="b"*64,
                       dependencies={"lean-toolchain": digest(ROOT / "lean-toolchain")})
        with patch.object(codec_replay, "_build", side_effect=[receipt, dict(receipt, dependencies={})]):
            with self.assertRaisesRegex(CheckError, "changed during replay"):
                c.replay(self.schema, self.source, ROOT, self.out)
        self.assertFalse((self.out / "report.json").exists())

    @unittest.skipUnless(os.getenv("SRBL_E2E") == "1", "two fresh Lean builds")
    def test_full_replay(self):
        result = c.replay(self.schema, self.source, ROOT, self.out)
        self.assertEqual(result["status"], "conditional")
        self.assertEqual(result["source_correspondence"], "open")
        self.assertEqual(result["sdk_correspondence"], "open")
        self.assertEqual(result["host_correspondence"], "open")
        self.assertEqual(json.loads((self.out / "report.json").read_text()), result)
        row, = result["records"]
        self.assertEqual(len(row["statements"]), 8)
        self.assertEqual((self.out / "initial/checked.json").read_bytes(),
                         (self.out / "replay/checked.json").read_bytes())


if __name__ == "__main__":
    unittest.main()
