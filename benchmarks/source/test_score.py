"""Portable controls. The reports in this suite are synthetic parser fixtures."""
from hashlib import sha256
import json
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parent))
import score

CORPUS = Path(__file__).parent / "corpus" / "manifest.json"


def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(data if isinstance(data, str) else json.dumps(data))
    return path


class Scoring(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.cases, self.pins, self.props = score.corpus(CORPUS)

    def source(self, name="first"):
        folder = self.root / name
        replay = folder / "proofs/cap/replay"
        model = write(replay / "EndpointScan/Funs.lean", "model")
        proof = write(replay / score.PROOF_FILE, "proof")
        statement = "example"
        data = {"name": "Cap", "type": statement}
        write(replay / "proof.log", "SRBL_THEOREM_TYPE " + json.dumps(data))
        prop = dict(id="order-cap", description=self.cases["order-cap"]["description"], locked=True)
        row = dict(status="proved_under_assumptions", directory="proofs/cap", origin="supplied",
                   property=prop, replay="passed", theorem="Cap", model={"Funs.lean": score.digest(model)},
                   proof_sha256=score.digest(proof), statement_sha256=sha256(statement.encode()).hexdigest())
        project = dict(source_sha256=self.pins["source"], endpoints={"cap_order": row})
        body = dict(format="srbl-source-v1", packages={"matched-contract": project},
                    spec_sha256=self.pins["spec"], sources={"src/lib.rs": self.pins["source"]},
                    tools={}, assumptions=[])
        return write(folder / "source.json", dict(body, directory=str(folder), exit_code=0,
                                                  status="satisfied", sha256=score.fingerprint(body)))

    def lusterna(self):
        root = self.root / "contract"
        write(root / "src/lib.rs", (CORPUS.parent / "contract/src/lib.rs").read_text())
        folder = root / "lusterna"
        write(folder / "lusterna.json", score.read(CORPUS.parent / "lusterna.json"))
        write(folder / "properties.json", list(self.props.values()))
        write(folder / "report.md", r"""# Lusterna Verification Report

### Overview

| # | Property | Kind | Status | Proven theorems |
|---|----------|------|--------|-----------------|
| 1 | [order-cap](#property-1) | rule | Proven | 1/1 |
| 2 | [minimum-reserve](#property-2) | rule | Proven\* | 2/2 |
| 3 | [combine-lots](#property-3) | rule | Refuted | 0/1 |
| 4 | [remaining-credit](#property-4) | rule | Not run | 0/1 |
| 5 | [unit-price](#property-5) | rule | Skipped | 0/0 |
""")
        return root

    def test_denominator(self):
        result = score.score(CORPUS)
        for counts in result["summary"].values():
            self.assertEqual(counts["missing"], len(self.cases))
            self.assertIsNone(counts["match_fraction"])
        self.assertEqual(result["comparison"]["paired"], 0)

    def test_report_only(self):
        result = score.score(CORPUS, self.source(), lusterna=self.lusterna())
        summary = result["summary"]["lusterna"]
        self.assertEqual(summary["executed"], 3)
        self.assertEqual(summary["missing"], len(self.cases) - 5)
        self.assertEqual(summary["contradictions"], ["combine-lots"])
        self.assertEqual(summary["expected_matches"], 1)
        self.assertEqual(result["cases"][0]["lusterna"]["evidence"], "report_only")
        self.assertEqual(result["cases"][1]["lusterna"]["verdict"], "Conditional")
        self.assertEqual(result["comparison"]["paired"], 1)
        self.assertEqual(result["comparison"]["matching_verdicts"], 1)

    def test_false_credit_and_changed_observation(self):
        for file in ("SrblProof.lean", "EndpointScan/Funs.lean", "proof.log"):
            with self.subTest(file=file):
                source = self.source()
                write(source.parent / "proofs/cap/replay" / file, "changed")
                result = score.score(CORPUS, source)
                self.assertEqual(result["summary"]["srbl"]["invalid_credits"], ["order-cap"])
                self.assertEqual(result["summary"]["srbl"]["expected_matches"], 0)
        self.assertEqual(score.summarize({"c": {"verdict": "Proven"}}, {"c": {"expected": "Refuted"}})
                         ["contradictions"], ["c"])

    def test_repeat_and_receipt(self):
        first, second = self.source(), self.source("repeat")
        self.assertTrue(score.score(CORPUS, first, second)["comparison"]["receipt_match"])
        with self.assertRaises(score.CheckError):
            score.score(CORPUS, first, first)
        data = score.read(first)
        data["assumptions"] = ["changed"]
        with self.assertRaises(score.CheckError):
            score.score(CORPUS, write(first, data))

    def test_other_subjects(self):
        root = self.lusterna()
        write(root / "src/lib.rs", "different")
        with self.assertRaises(score.CheckError):
            score.score(CORPUS, lusterna=root)
        root = self.lusterna()
        write(root / "lusterna/properties.json", [])
        with self.assertRaises(score.CheckError):
            score.score(CORPUS, lusterna=root)

    def test_different_translation_scope(self):
        root = self.lusterna()
        path = root / "lusterna/lusterna.json"
        data = score.read(path)
        data["entrypoints"] = []
        write(path, data)
        with self.assertRaises(score.CheckError):
            score.score(CORPUS, lusterna=root)

    def test_malformed_overview(self):
        root = self.lusterna()
        text = (root / "lusterna/report.md").read_text()
        for row in (text.replace("1/1", "0/1"), text.replace("order-cap", "other"),
                    text + text.splitlines()[6]):
            with self.assertRaises(score.CheckError):
                score.overview(row, self.props)


if __name__ == "__main__":
    unittest.main()
