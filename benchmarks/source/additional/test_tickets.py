"""Portable fixture checks. See README for the Lean replay command."""
import json
from pathlib import Path
import tempfile
import sys
import unittest

if __package__:
    from .prepare import HERE, prepare
else:
    from prepare import HERE, prepare

sys.path.insert(0, str(HERE.parents[2] / "cli"))
from srbl_core import formula
from srbl_core.spec_input import compile_spec


class TicketCases(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.out = Path(work.name) / "ticket"
        prepare(self.out)
        manifest = json.loads((self.out / "manifest.json").read_text())
        self.cases = manifest["cases"]
        self.spec = json.loads((self.out / manifest["spec"]).read_text())
        self.other = json.loads((self.out / manifest["lusterna_spec"]).read_text())

    def test_matched_rules(self):
        names = [c["endpoint"] for c in self.cases]
        scan = {"packages": {"ticket-contract": {"endpoints": [dict(name=n, abi={}) for n in names]}}}
        rules, summary = compile_spec(self.spec, scan)
        self.assertEqual(summary["excluded"], [])
        self.assertEqual(len(self.cases), len(self.other["properties"]))
        self.assertEqual(len(self.cases), len({c["lusterna_id"] for c in self.cases}))
        self.assertEqual([c["endpoint"] for c in self.cases if c["expected"] == "Refuted"], ["allocate"])
        for case, prop in zip(self.cases, self.other["properties"]):
            endpoint = case["endpoint"]
            rule, = rules[case["package"], endpoint]
            self.assertNotIn("unsupported", rule)
            self.assertTrue(rule["locked"] and prop["locked"])
            self.assertEqual((rule["id"], rule["description"]), (prop["title"], prop["natspec"]))
            self.assertEqual(prop["id"], case["lusterna_id"])
            self.assertEqual(prop["kind"], {"Rule": {"fns": ["Ticket::" + endpoint]}})
            self.assertIn("crate::Ticket::" + endpoint, self.other["entrypoints"])

    def test_branches_and_bounds(self):
        rules = {c["endpoint"]: c["rule"] for c in self.cases}
        for name, kind in (("gross_limit", "U64"), ("receivable", "I64"), ("reserve_amount", "U128")):
            self.assertIn("Std." + kind, rules[name]["proposition"])
        change = formula.parse(formula.operation("expr", rules["change_due"]["formula"], None))
        self.assertEqual(change.conditions, ("(¬ (x.val < y.val) → y.val ≤ x.val)",))
        total = formula.parse(formula.operation("expr", rules["booking_total"]["formula"], None))
        self.assertEqual(len(total.conditions), 2)
        self.assertIn("25", total.conditions[-1])
        self.assertEqual(rules["allocate"], {"operation": "max"})


if __name__ == "__main__":
    unittest.main()
