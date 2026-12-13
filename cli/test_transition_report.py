"""Strict transition disposition and replay controls."""
import copy
import os
from pathlib import Path
import tempfile
import unittest

from srbl_core import transition_report as tr
from srbl_core.execution import CheckError


class TransitionTests(unittest.TestCase):
    def test_incomplete_schema_keeps_all_endpoints_open(self):
        names = ["p::one", "p::two"]
        report = {"repository": {"endpoint_index": {}, "inventory": names + ["q::other"]}}
        with tempfile.TemporaryDirectory() as work:
            root = Path(work)
            rows = tr.attach(report, root, root, root, "p", {}, {"directory": "0"})
            self.assertEqual(list(rows), names)
            for row in rows.values():
                self.assertEqual((row["status"], row["correspondence"]), ("open", "open"))
                self.assertIn("codec", row["diagnostic"])
                self.assertNotIn("statements", row)

    def test_source_required(self):
        for source in ({"status": "open"}, {"status": "resolved", "trait_impl": True}):
            with self.assertRaisesRegex(tr.UnsupportedTransition, "resolved inherent"):
                tr.project({}, source, "init")

    @unittest.skipUnless(os.getenv("SRBL_TRANSITION_RUN"), "requires strict registry receipt")
    def test_registry(self):
        folder = Path(os.environ["SRBL_TRANSITION_RUN"])
        report = tr.read(folder / "hybrid.json")
        package = "strict-registry"
        base = folder / "correspondence/0"
        rows = report["strict"]["endpoints"]
        init = rows[package + "::initialize"]["transition"]
        self.assertEqual(init["status"], "checked_under_model")
        self.assertEqual(init["writes"], 2)
        self.assertEqual(set(init["statements"]), {"RecordProof.Ledger." + name for name in
                                                   ("committed", "second_failure", "rollback")})
        self.assertEqual(rows[package + "::read"]["transition"]["status"], "open")
        self.assertTrue(all(r["transition"]["correspondence"] == "open" for r in rows.values()))
        self.assertTrue(all("production host" in r["open"] for r in rows.values()))
        dependencies = {}
        tr.inspect(folder, report, package, base, dependencies.__setitem__)
        self.assertIn("SorobanLean/SDK/OrderedWrites.lean", dependencies)
        edited = copy.deepcopy(report)
        edited["strict"]["endpoints"][package + "::initialize"]["transition"]["writes"] = 1
        with self.assertRaisesRegex(CheckError, "different transition projection"):
            tr.inspect(folder, edited, package, base, dependencies.__setitem__)
        changed = copy.deepcopy(report["repository"]["endpoint_index"][package + "::initialize"]["source"])
        changed["source_sha256"] = "0" * 64
        with self.assertRaisesRegex(tr.UnsupportedTransition, "different source bytes"):
            tr.project(tr.read(base / "transitions/contract.llbc"), changed, "initialize")


if __name__ == "__main__":
    unittest.main()
