"""Host dependency inventory tests. Run with SRBL_E2E=1 for the offline THIR build."""
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import host_dependencies as h
from srbl_core.execution import CheckError


SOURCE = '''
// impl VmCallerEnv for Host { fn dummy0() {} }
macro_rules! unrelated { () => { impl VmCallerEnv for Host { fn vec_len() {} } } }
impl VmCallerEnv for Host {
    fn get_ledger_sequence(&self) {
        let _ = "not_a_call()";
        self.with_ledger_info(|li| li.sequence_number.into())
    }
    generate!(obj_from_u64, u64);
    fn dummy0() {}
    #[cfg(feature = "a")] fn map_put() {}
    #[cfg(not(feature = "a"))] fn map_put() {}
}
impl Host {
    fn with_ledger_info(&self) { self.borrow::<u32>(); }
    fn borrow<T>(&self) { self.with_ledger_info(); }
    fn vec_len() {}
}
'''


class HostDependencyTests(unittest.TestCase):
    def setUp(self):
        d = tempfile.TemporaryDirectory()
        self.addCleanup(d.cleanup)
        self.root = Path(d.name)
        (self.root / "Cargo.toml").write_text('[package]\nname = "soroban-env-host"\nversion = "30.0.1"\n')
        (self.root / "src").mkdir()
        (self.root / "src/host.rs").write_text(SOURCE)

    def test_inventory_preserves_missing_ambiguous_and_unresolved(self):
        result = h.inventory(self.root)
        rows = {r["name"]: r for r in result["imports"]}
        self.assertEqual(len(rows), 200)
        self.assertEqual(result["uncatalogued"], ["dummy0"])
        self.assertEqual(rows["vec_len"]["status"], "missing")
        self.assertEqual(rows["map_put"]["status"], "ambiguous")
        self.assertIsNone(rows["map_put"]["root"])
        self.assertEqual(rows["obj_from_u64"]["status"], "macro_candidate")
        self.assertEqual(result["nodes"][rows["obj_from_u64"]["root"]]["unresolved"], ["generate!"])
        getter = rows["get_ledger_sequence"]
        self.assertEqual(getter["import_id"], "x.3")
        self.assertEqual(result["nodes"][getter["root"]]["unresolved"], ["into"])
        self.assertEqual({result["nodes"][k]["name"] for k in getter["reachable"]},
                         {"get_ledger_sequence", "with_ledger_info", "borrow"})
        self.assertTrue(all(r["host_correspondence"] == "open" for r in rows.values()))
        self.assertEqual(json.loads(json.dumps(result)), result)

    def test_pins_and_changes(self):
        result = h.inventory(self.root)
        self.assertEqual(h.inventory(self.root), result)
        (self.root / "src/other.rs").write_text("fn other() {}")
        self.assertNotEqual(h.inventory(self.root)["source_sha256"], result["source_sha256"])
        with patch.object(h, "_inputs", side_effect=[{}, {"changed": "x"}]), self.assertRaises(CheckError):
            h.inventory(self.root)
        with self.assertRaises(CheckError):
            h.inventory(self.root, features=["recording_mode"])
        with self.assertRaises(CheckError):
            h.inventory(self.root, compiler=True)  # missing lockfile

    def test_typed_graph_preserves_closures_and_opaque_calls(self):
        prefix = "soroban_env_host[abcd]::host::{impl#3}::"
        key = prefix + "get_ledger_sequence"
        callback = key + "::{closure#0}"
        text = f"""DefId(0:1 ~ {key}):
Thir {{
    body_type: Fn(fn(soroban_env_common::VmCaller<'a, Host>)),
    attributes: {{}},
    span: src/host.rs:11:1: 12:2 (#0),
    kind: Call {{
        ty: FnDef(
            DefId(0:2 ~ {prefix}helper),
        ),
    }},
    closure_id: DefId(0:3 ~ {callback}),
}}
DefId(0:2 ~ {prefix}helper):
Thir {{
    kind: Call {{
        ty: FnDef(
            DefId(2:3 ~ core[1234]::FnOnce::call_once),
        ),
    }},
}}
DefId(0:3 ~ {callback}):
Thir {{
    kind: Call {{
        ty: Binder,
    }},
}}
"""
        nodes = h._thir_graph(text.encode())
        self.assertTrue(nodes[key]["entry"])
        self.assertEqual(nodes[key]["line"], 11)
        self.assertEqual(nodes[key]["direct"], [prefix + "helper"])
        self.assertEqual(set(nodes[key]["calls"]), {prefix + "helper", callback})
        self.assertEqual(nodes[prefix + "helper"]["unresolved"], ["core[1234]::FnOnce::call_once"])
        self.assertEqual(nodes[callback]["indirect_calls"], 1)
        for malformed in ("", text + text, text.rstrip()[:-1], text.replace("Thir {", "Other {")):
            with self.assertRaises(CheckError):
                h._thir_graph(malformed.encode())

    @unittest.skipUnless(os.getenv("SRBL_E2E") == "1", "requires pinned nightly and cached host")
    def test_production_compiler(self):
        registry = Path(os.getenv("CARGO_HOME", Path.home() / ".cargo")) / "registry/src"
        root, = registry.glob("*/soroban-env-host-30.0.1")
        result = h.inventory(root, compiler=True)
        self.assertEqual(result["coverage"], dict(imports=200, unique_roots=200,
                         unique_dispatchers=200, dispatch_trait_references=200))
        self.assertEqual(result["uncatalogued"], ["dummy0", "protocol_gated_dummy"])
        rows = {r["name"]: r for r in result["imports"]}
        for name, calls in (("get_ledger_sequence", {"with_ledger_info", "try_borrow_ledger"}),
                            ("obj_from_u64", {"add_host_object"}), ("map_put", {"visit_obj", "add_host_object"})):
            row = rows[name]
            self.assertEqual(row["host_correspondence"], "open")
            self.assertGreater(row["unresolved_nodes"], 0)
            self.assertTrue(calls <= {result["nodes"][k]["name"] for k in row["reachable"]})


if __name__ == "__main__":
    unittest.main()
