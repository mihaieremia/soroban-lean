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

    @unittest.skipUnless(os.getenv("SRBL_TRANSITION_RUN"), "requires strict registry capture")
    def test_map_flow(self):
        folder = Path(os.environ["SRBL_TRANSITION_RUN"])
        report = tr.read(folder / "hybrid.json")
        source = report["repository"]["endpoint_index"]["strict-registry::read"]["source"]
        doc = tr.read(folder / "correspondence/0/transitions/contract.llbc")
        model = tr.project(doc, source, "read")
        self.assertEqual(model["key"], ("strict_registry::DataKey", "Accounts"))
        self.assertEqual(model["record"], "strict_registry::Position")
        init = tr.project(doc, report["repository"]["endpoint_index"]["strict-registry::initialize"]["source"],
                          "initialize")
        self.assertEqual(tr.transition_chain.matching_slot(init, model), 0)
        duplicate = copy.deepcopy(init)
        duplicate["writes"][1]["key"] = model["key"]
        self.assertIsNone(tr.transition_chain.matching_slot(duplicate, model))
        duplicate["writes"][1]["value"] = init["writes"][0]["value"]
        self.assertEqual(tr.transition_chain.matching_slot(duplicate, model), 1)
        self.assertEqual(tr._subject({}, model, {"init": init})["writers"][0]["endpoint"], init["endpoint"])
        self.assertEqual([x["callee"].split("::")[-1] for x in model["calls"]],
                         ["storage", "persistent", "get", "branch", "from_residual", "get"])
        fn = doc["translated"]["fun_decls"][model["declaration"]]
        ops = fn["body"]["Structured"]["body"]["statements"]
        switch = next(op["kind"]["Switch"] for op in ops if "Switch" in op["kind"])
        tags = switch["data"]["branches"]
        tags[0][1] = 1
        with self.assertRaisesRegex(tr.UnsupportedTransition, "changed Option branch"):
            tr.project(doc, source, "read")
        tags[0][1] = 0
        lookup = next(op for op in ops if op["id"] == model["calls"][-1]["statement"])
        args = lookup["kind"]["Call"]["call"]["args"]
        args[1] = args[0]
        with self.assertRaises(tr.UnsupportedTransition):
            tr.project(doc, source, "read")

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
        read = rows[package + "::read"]["transition"]
        self.assertEqual(read["status"], "checked_under_model")
        self.assertEqual(read["writes"], 0)
        self.assertEqual(set(read["statements"]), {"RecordProof.Ledger." + name for name in
                                                   tr.map_read_transition.NAMES + ["Chain0.after_commit",
                                                                                   "Chain0.after_failure"]})
        self.assertEqual(read["chains"], ["strict_registry::Registry::initialize"])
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
