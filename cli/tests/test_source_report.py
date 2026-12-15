"""Property reports must never promote unsupported, incomplete or stale results."""
from copy import deepcopy
import json
from pathlib import Path
import tempfile
import unittest

from srbl_core.source_report import render


PIN = "a" * 64


def checked(status="proved_under_assumptions", **fields):
    return dict(status=status, proof_sha256=PIN, statement_sha256=PIN, theorem="Claim",
                replay="passed", origin="supplied", **fields)


class SourceReport(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.out = Path(temp.name)
        self.endpoints = {}
        self.package = dict(inventory="discovered", endpoints=self.endpoints)
        self.report = dict(packages={"p": self.package}, status="incomplete", exit_code=3)

    def read(self):
        original = deepcopy(self.report)
        render(self.out, self.report)
        self.assertEqual(self.report, original)
        self.markdown = (self.out / "README.md").read_text()
        return json.loads((self.out / "report.json").read_text())

    def test_scopes_and_evidence(self):
        (self.out / "proof files").mkdir()
        self.package["host"] = dict(coverage=dict(imports=6, model_references=3))
        self.endpoints.update(
            cap=dict(properties=[checked(directory="proof files", file="src/lib.rs",
                                         span=dict(beg=dict(line=19)), goal=dict(statement="x | y <z>")),
                                 checked("refuted", counterexample=dict(negation_sha256=PIN))]),
            vector=checked("checked_under_adapter", adapter=dict(assumptions=["vector model"])),
            opaque=dict(status="translation_blocked", diagnostics=["opaque call"]),
            unknown=dict(status="no_rule"), omitted=dict(status="out_of_scope"))
        summary = self.read()
        coverage = summary["coverage"]
        self.assertEqual(coverage["verdicts"], dict(Proven=2, Refuted=1, Unprovable=1, Open=1))
        self.assertEqual(coverage["proven_native"], 1)
        self.assertEqual(coverage["proven_under_adapter"], 1)
        self.assertEqual(summary["excluded"], ["p::omitted"])
        self.assertIn("vector model", self.markdown)
        self.assertIn("src/lib.rs:19", self.markdown)
        self.assertIn("3 / 6", self.markdown)
        self.assertIn("opaque call", self.markdown)
        self.assertIn("proof%20files/", self.markdown)
        self.assertIn(r"x \| y &lt;z&gt;", self.markdown)

    def test_no_credit_for_missing_evidence(self):
        self.endpoints.update(a=dict(status="proved_under_assumptions"), b=checked("refuted"),
                              c=checked(findings=["trivial"]), d=checked())
        self.endpoints["d"].pop("replay")
        self.assertEqual(self.read()["coverage"]["verdicts"]["Open"], 4)

    def test_changed_run(self):
        self.report.update(status="changed", exit_code=4)
        self.endpoints["a"] = checked()
        prop = self.read()["properties"][0]
        self.assertEqual(prop["verdict"], "Open")
        self.assertEqual(prop["obligations"][0]["verdict"], "Open")

    def test_all_phases_required(self):
        meta = dict(id="range", kind="invariant", locked=True, description="state in bounds")
        self.report["spec"] = dict(properties=[dict(**meta, selected=["p::init", "p::add"])])
        common = dict(initializers=["init"], transitions=["add"])
        self.endpoints["init"] = checked(property=meta, invariant=dict(**common, phase="initialization"))
        self.assertEqual(self.read()["properties"][0]["verdict"], "Open")
        self.assertIn("Missing obligations for p::add", self.markdown)
        self.endpoints["add"] = checked(property=meta, invariant=dict(**common, phase="initialization"))
        self.assertEqual(self.read()["properties"][0]["verdict"], "Open")
        self.endpoints["add"]["invariant"]["phase"] = "preservation"
        summary = self.read()
        self.assertEqual(summary["coverage"]["obligations"], 2)
        self.assertEqual(summary["coverage"]["properties"], 1)
        self.assertEqual(summary["properties"][0]["verdict"], "Proven")
        self.assertIn("preservation", self.markdown)

    def test_storage_theorems_keep_separate_scopes(self):
        self.package.update(automatic=dict(proof_sha256=PIN), replay="passed", receipt=PIN,
                            drafts=[dict(template=t, theorem=t, endpoints=["get", "put"])
                                    for t in ("readBack", "typedSlot")])
        self.endpoints.update(get=dict(status="checked_under_adapter"), put=dict(status="checked_under_adapter"))
        coverage = self.read()["coverage"]
        self.assertEqual(coverage["proven_under_adapter"], 2)
        self.assertEqual(coverage["proven_native"], 0)
        self.package.pop("receipt")
        self.assertEqual(self.read()["coverage"]["verdicts"]["Open"], 2)
