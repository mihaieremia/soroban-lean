"""Portable controls for the post-hoc check of refuted benchmark properties."""
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from benchmarks.qualification import audit_negations as neg
from benchmarks.qualification import prepare


class Negations(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.directory = Path(temp.name)
        self.project = next(p for p in prepare.manifest()["projects"] if p["scope"] == "matched")
        case = self.case = next(c for c in self.project["cases"] if c["expected"] == "Refuted")
        self.report = dict(cases={c["id"]: dict(verdict="Refuted" if c == case else "Open")
                                  for c in self.project["cases"]})
        self.tag = dict(id=case["lusterna_id"], module="Spec.Candidate", name="Spec.Candidate.claim",
                        title=case["id"], issues=[], dropsWrites=False, axioms=["sorryAx"],
                        function=".".join([case["package"].replace("-", "_"),
                                           self.project["struct"], case["endpoint"]]))

    def candidates(self, *rows):
        (self.directory / "audit.log").write_text("\n".join(map(json.dumps, rows)) + "\n")
        return neg.tagged_claims(self.directory, self.project, self.report)

    def test_exact_negation(self):
        claims = self.candidates(self.tag)
        key = self.case["id"]
        self.assertEqual(list(claims), [key])
        self.assertEqual(claims[key]["inputs"], self.case["sample"])
        code = neg.proof(key, claims[key])
        self.assertIn("¬ (statement_of Spec.Candidate.claim", code)
        self.assertEqual(code.count("Spec.Candidate.claim"), 1)
        self.assertIn("decide +kernel", code)
        self.assertIn("#print axioms", code)
        with self.assertRaises(neg.CheckError):
            neg.proof(key, dict(claims[key], inputs=[0, 2**32]))

    def test_substitutions(self):
        for changed in [dict(function="other"), dict(name="Spec.foo\n#eval 0"), dict(title="other"),
                        dict(id=999), dict(issues=["unsupported"]), dict(axioms=[]), dict(dropsWrites=True)]:
            with self.subTest(changed=changed), self.assertRaises(neg.CheckError):
                self.candidates(dict(self.tag, **changed))
        with self.assertRaises(neg.CheckError):
            self.candidates(self.tag, self.tag)
        with self.assertRaises(neg.CheckError):
            self.candidates()

    def test_changed_receipt(self):
        folder = self.directory / "prior"
        rel = "1/" + self.project["id"]
        (folder / rel).mkdir(parents=True)
        prepare.write_json(folder / rel / "audit.json", self.report)
        prepare.write_json(folder / "summary.json", dict(
            format="srbl-external-audit-v1", reports={rel: "0" * 64}, reported={"Refuted": 1},
            manifest_sha256=prepare.digest(prepare.FIXTURES / "manifest.json")))
        out = self.directory / "rebuild"
        with patch.object(neg, "rebuild") as build, patch("builtins.print"):
            self.assertEqual(neg.run(folder, out), 1)
            build.assert_not_called()
        self.assertEqual(neg.audit.read(out / "summary.json")["checked"], 0)
        with self.assertRaises(neg.CheckError):
            neg.run(folder, folder / "overwrite")

    def test_reject_unsafe_dependency(self):
        with self.assertRaises(neg.CheckError):
            neg.audit.check_dependencies("'T' depends on axioms: [sorryAx]\n", {"T"})
