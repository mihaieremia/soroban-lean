"""Compiler-backed storage operation checks, using a local offline capture."""
import copy
import os
from pathlib import Path
import unittest

from srbl_core import transition_report as tr, type_compiler
from srbl_core.storage_transition import UnsupportedTransition


@unittest.skipUnless(os.getenv("SRBL_STORAGE_OPS"), "requires StorageOperations.rs capture")
class StorageOperations(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root = Path(os.environ["SRBL_STORAGE_OPS"]).resolve()
        cls.doc = tr.read(cls.root / "capture/contract.llbc")
        cls.schema = type_compiler.extract(cls.root / "wasm/strict_registry.wasm", crate=cls.root)
        fixture = Path(__file__).resolve().parents[1] / "experiments/strict/StorageOperations.rs"
        cls.sources = {line.split("pub fn ")[1].split("(")[0]: dict(
            file="src/lib.rs", source_sha256=tr.digest(fixture), line=i, end_line=i, status="resolved")
            for i, line in enumerate(fixture.read_text().splitlines(), 1) if "pub fn " in line}

    def test_inventory(self):
        names = {f"{op}_{d}" for op in ("has", "get", "remove") for d in ("persistent", "temporary", "instance")}
        self.assertEqual(names, set(self.sources))
        self.assertEqual(names, {fn["name"] for fn in self.schema["functions"]})
        for name in sorted(names):
            with self.subTest(name=name):
                op, durability = name.split("_")
                model = tr.project(self.doc, self.sources[name], name)
                self.assertEqual((model["operation"], model["durability"]), (op, durability))
                self.assertEqual(len(model["writes"]), int(op == "remove"))
                self.assertEqual(model["key"], ("strict_registry::DataKey", "Amount"))
                proof = tr.plan(dict(schema=self.schema, transition=model))
                self.assertIn(f".{durability}, T_DataKey.codec", proof["source"])
                self.assertIn(f"RecordProof.Ledger.{op}_return", proof["theorems"])
                self.assertEqual(len(proof["theorems"]), 4 if op == "remove" else 3)

    def test_mismatch(self):
        name = "get_persistent"
        model = tr.project(self.doc, self.sources[name], name)
        schema = copy.deepcopy(self.schema)
        next(f for f in schema["functions"] if f["name"] == name)["outputs"] = ["bool"]
        with self.assertRaisesRegex(UnsupportedTransition, "different storage operation ABI"):
            tr.plan(dict(schema=schema, transition=model))
        fn = self.doc["translated"]["fun_decls"][model["declaration"]]
        stmts = fn["body"]["Structured"]["body"]["statements"]
        call = next(op["kind"]["Call"] for op in stmts if op["id"] == model["calls"][-1]["statement"])
        args = call["call"]["args"]
        old = args[0]
        try:
            args[0] = args[1]
            with self.assertRaisesRegex(UnsupportedTransition, "different storage receiver"):
                tr.project(self.doc, self.sources[name], name)
        finally:
            args[0] = old


if __name__ == "__main__":
    unittest.main()
