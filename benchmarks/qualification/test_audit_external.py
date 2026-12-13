"""Portable controls for the optional audit of trusted Lusterna results."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from benchmarks.qualification import audit_external as audit
from benchmarks.qualification import prepare


class ExternalAudit(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.project = next(p for p in prepare.manifest()["projects"] if p["scope"] == "matched")
        self.cases = self.project["cases"]
        self.first = self.cases[0]
        self.name = "Spec.Test.first"
        self.line = dict(name=self.name, module="Spec.Test", id=1, title=self.first["id"],
                         function=".".join([self.first["package"].replace("-", "_"),
                                            self.project["struct"], self.first["endpoint"]]),
                         issues=[], axioms=[], dropsWrites=False)
        self.table = "# Lusterna Verification Report\n### Overview\n"
        for i, status in enumerate(["Proven", "Open", "Refuted", "Unprovable", "Unknown"], 1):
            self.table += (f"| {i} | [{self.cases[i-1]['id']}](#property-{i}) | rule | "
                           f"{status} | {int(status == 'Proven')}/1 |\n")
        self.printed = f"'{self.name}' depends on axioms: [propext,\n Classical.choice, Quot.sound]\n"

    def check(self, line, printed):
        rows = audit.overview(self.table, self.cases)
        audit.check_output(json.dumps(line) + "\n" + printed, self.project, rows, {self.name})
        return rows

    def test_only_exact_proven(self):
        rows = self.check(self.line, self.printed)
        self.assertEqual([r["audited"] for r in rows.values()], [True, False, False, False, False])
        self.assertEqual(rows[self.cases[2]["id"]]["verdict"], "Refuted")
        self.assertEqual(rows[self.cases[4]["id"]]["verdict"], "Unknown")
        self.assertEqual(set(rows[self.first["id"]]["theorems"][self.name]["axioms"]), audit.STANDARD)

    def test_untrusted_or_missing_dependencies(self):
        for text in ("", self.printed * 2, self.printed.replace("propext", "sorryAx"),
                     self.printed.replace("propext", "externalAssumption")):
            with self.subTest(text=text), self.assertRaises(audit.CheckError):
                self.check(self.line, text)
        self.assertEqual(audit.check_dependencies("'T' does not depend on any axioms\n", {"T"}), {"T": []})

    def test_wrong_labels_or_computation(self):
        for values in (dict(title="different"), dict(function="wrong.root"), dict(issues=["open"]),
                       dict(dropsWrites=True), dict(axioms=["sorryAx"]), dict(name="unrelated")):
            with self.subTest(values=values), self.assertRaises(audit.CheckError):
                self.check(dict(self.line, **values), self.printed)
        with self.assertRaises(audit.CheckError):
            audit.select_proven({"Spec.invalid\n#eval 0": "Proven"})

    def test_missing_or_inconsistent_overview(self):
        for text in (self.table.split("| 5 |")[0], self.table.replace("1/1", "0/1"),
                     self.table.replace(self.first["id"], "unknown")):
            with self.assertRaises(audit.CheckError):
                audit.overview(text, self.cases)

    def test_reject_drift_without_rebuild(self):
        project = self.root / "sample"
        prepare.materialize(project, self.project)
        inputs = project / "contract"
        folder = inputs / "lusterna"
        folder.mkdir()
        spec = audit.read(project / "lusterna.json")
        prepare.write_json(folder / "lusterna.json", spec)
        prepare.write_json(folder / "properties.json", spec["properties"])
        (folder / "report.md").write_text(self.table)
        self.assertEqual(len(audit.labels(inputs, project, self.project)), len(self.cases))
        spec["properties"][0]["natspec"] = "changed"
        prepare.write_json(folder / "properties.json", spec["properties"])
        with self.assertRaisesRegex(audit.CheckError, "changed locked"):
            audit.labels(inputs, project, self.project)

    def test_missing_trial_keeps_denominator(self):
        reports = self.root / "reports"
        reports.mkdir()
        dest = self.root / "audit"
        with patch.object(audit, "rebuild") as build, patch("builtins.print"):
            self.assertEqual(audit.run(reports, dest, [1], [self.project["id"]], 1), 1)
            build.assert_not_called()
        summary = audit.read(dest / "summary.json")
        self.assertEqual(summary["reported"], {"Missing": len(self.cases)})
        self.assertEqual(summary["audited_proven"], 0)
        with self.assertRaises(audit.CheckError):
            audit.run(reports, reports / "overwrite", [1], [self.project["id"]], 1)
