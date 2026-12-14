"""Use the TTL capture produced by experiments/strict/check_projections.py."""
import copy
import os
from pathlib import Path
import unittest

from srbl_core import transition_report as tr, type_compiler
from srbl_core.storage_transition import UnsupportedTransition


@unittest.skipUnless(os.getenv("SRBL_TTL_RUN"), "requires a TTL fixture capture")
class TtlTransition(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = Path(os.environ["SRBL_TTL_RUN"]).resolve()
        cls.doc = tr.read(root / "capture/contract.llbc")
        cls.schema = type_compiler.extract(root / "wasm/strict_registry.wasm", crate=root)
        src = Path(__file__).resolve().parents[1] / "experiments/strict/TtlOperations.rs"
        cls.sources = {line.split("pub fn ")[1].split("(")[0]: dict(
            file="src/lib.rs", source_sha256=tr.digest(src), line=n, end_line=n + 2, status="resolved")
            for n, line in enumerate(src.read_text().splitlines(), 1) if "pub fn " in line}

    def test_instance_scope_and_data_key(self):
        for name, src in self.sources.items():
            model = tr.project(self.doc, src, name)
            if name in ("renew_instance", "renew_code"):
                self.assertIsNone(model["key"])
                self.assertIn("InstanceTtl.request ctx ext", model["source"])
            else:
                self.assertEqual(model["key"], ("strict_registry::DataKey", "Amount"))
                self.assertIn(".data (target ctx).d", model["source"])
            schema = copy.deepcopy(self.schema)
            fn = next(fn for fn in schema["functions"] if fn["name"] == name)
            fn["inputs"][0]["type"] = "i32"
            with self.assertRaisesRegex(UnsupportedTransition, "different TTL ABI"):
                tr.plan(dict(schema=schema, transition=model))

    def test_argument_order(self):
        name = "renew_temp"
        model = tr.project(self.doc, self.sources[name], name)
        self.assertIn(".threshold a1 a0", model["source"])
        self.assertEqual(model["slots"], [1, 0])
        fn = self.doc["translated"]["fun_decls"][model["declaration"]]
        ops = fn["body"]["Structured"]["body"]["statements"]
        args = next(o["kind"]["Call"]["call"]["args"] for o in ops if o["id"] == model["calls"][-1]["statement"])
        old = args[:]
        try:
            args[-2], args[-1] = args[-1], args[-2]
            changed = tr.project(self.doc, self.sources[name], name)
            self.assertIn(".threshold a0 a1", changed["source"])
            args[0] = args[1]
            with self.assertRaisesRegex(UnsupportedTransition, "different TTL receiver"):
                tr.project(self.doc, self.sources[name], name)
        finally:
            args[:] = old


@unittest.skipUnless(os.getenv("SRBL_WRITE_TTL_RUN"), "requires a write and renew fixture capture")
class WriteTtlTransition(unittest.TestCase):
    def test_key_and_value_binding(self):
        from unittest.mock import patch
        from srbl_core.ttl_transition import WriteTtl
        root = Path(os.environ["SRBL_WRITE_TTL_RUN"]).resolve()
        doc = tr.read(root / "capture/contract.llbc")
        src = root / "src/lib.rs"
        source = dict(file="src/lib.rs", source_sha256=tr.digest(src), line=9, end_line=14, status="resolved")
        model = tr.project(doc, source, "save_and_renew")
        self.assertEqual(model["slots"], [[1, 2], [2, 3, 4]])
        original = WriteTtl.call

        def replace_key(scope, item, local, stmt):
            result = original(scope, item, local, stmt)
            if len(scope.writes) == 2:
                scope.writes[0]["key"] = ("strict_registry::DataKey", "Other")
            return result

        with patch.object(WriteTtl, "call", replace_key):
            with self.assertRaisesRegex(UnsupportedTransition, "written data key"):
                tr.project(doc, source, "save_and_renew")
        schema = type_compiler.extract(root / "wasm/strict_registry.wasm", crate=root)
        fn = next(fn for fn in schema["functions"] if fn["name"] == "save_and_renew")
        fn["inputs"][0]["type"] = "u128"
        with self.assertRaisesRegex(UnsupportedTransition, "different TTL ABI"):
            tr.plan(dict(schema=schema, transition=model))


if __name__ == "__main__":
    unittest.main()
