"""Portable agreement checks for the examples. No Rust or external agents required."""
import json
from pathlib import Path
import re
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare import HERE, prepare

sys.path.insert(0, str(HERE.parents[2] / "cli"))
from srbl_core.spec_input import compile_spec


class MatchedSource(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.out = Path(tmp.name) / "prepared"
        prepare(self.out)
        self.corpus = json.loads((self.out / "manifest.json").read_text())

    def test_exact_inputs(self):
        for name in ("source", "spec", "lusterna_spec"):
            path = self.corpus[name]
            self.assertEqual((self.out / path).read_bytes(), (HERE / path).read_bytes())
        lock = (self.out / "contract/Cargo.lock").read_text()
        self.assertEqual(lock.count('name = "matched-contract"'), 1)
        self.assertNotIn('name = "fee-split-contract"', lock)
        with self.assertRaises(FileExistsError):
            prepare(self.out)

    def test_every_endpoint_has_one_locked_rule(self):
        source = (self.out / self.corpus["source"]).read_text()
        names = re.findall(r"pub fn (\w+)\(", source)
        cases = self.corpus["cases"]
        self.assertCountEqual(names, [c["endpoint"] for c in cases])
        self.assertEqual(len(names), len(set(names)))
        self.assertEqual(len(cases), len({c["lusterna_id"] for c in cases}))
        scan = {"packages": {"matched-contract": {"endpoints": [dict(name=n, abi={}) for n in names]}}}
        spec = json.loads((self.out / self.corpus["spec"]).read_text())
        choices, summary = compile_spec(spec, scan)
        self.assertEqual(summary["excluded"], [])
        other = json.loads((self.out / self.corpus["lusterna_spec"]).read_text())
        self.assertEqual(len(cases), len(other["properties"]))
        for case, prop in zip(cases, other["properties"]):
            endpoint = case["endpoint"]
            rule, = choices[case["package"], endpoint]
            self.assertTrue(rule["locked"] and prop["locked"])
            self.assertIn("operation", rule)
            self.assertEqual(rule["id"], prop["title"])
            self.assertEqual(rule["description"], prop["natspec"])
            self.assertEqual(prop["id"], case["lusterna_id"])
            self.assertEqual(prop["kind"], {"Rule": {"fns": ["Market::" + endpoint]}})
            self.assertIn("crate::Market::" + endpoint, other["entrypoints"])


if __name__ == "__main__":
    unittest.main()
