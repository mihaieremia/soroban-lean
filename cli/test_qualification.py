"""Synthetic fresh-check results exercise automated qualification independently of Cargo and Lean."""
from argparse import Namespace
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core.check import read, result
from srbl_core.execution import CheckError, digest, write_json
from srbl_core.qualification import qualify


class QualificationTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.args = Namespace(out=self.root / "trial", require=["wasm_test", "wasm_test"], expect=None)
        self.calls = []
        self.export = False
        self.change = lambda draft, claim: None
        checker = patch("srbl_core.qualification.check", side_effect=self.fresh)
        self.check = checker.start()
        self.addCleanup(checker.stop)

    def fresh(self, args):
        self.assertTrue(args.technical)
        self.assertIsNone(args.review)
        self.assertEqual(args.require, ["wasm_test"])
        run = args.out
        run.mkdir()
        goal = dict(id="rule", requires=["extracted_source"], endpoints=["compute"])
        goals = dict(package="fixture", goals=[goal])
        subject = dict(goals=goals, additional_scopes=args.require)
        draft = dict(format="srbl-review-v2", inputs={"model": "pin"}, missing=[], subject=subject)
        claim = dict(id="rule", goal=goal, package="fixture", endpoints=["compute"],
                     requested=["extracted_source", "wasm_test"], subject={"implementation": "body"},
                     evidence=dict(extracted_source="proved_under_assumptions", wasm_test="passed"),
                     assumptions=["bounded inputs"], missing=[])
        if self.export:
            log = run / "export/lean.log"
            log.parent.mkdir()
            log.write_text(f"timing and paths for {run}")
            subject["export"] = {"statement": "split"}
            claim["subject"]["export"] = dict(subject["export"], lean_log_sha256=digest(log))
        if run.name == "repeat":
            self.change(draft, claim)
        self.calls.append(claim)
        path = run / "review-draft.json"
        write_json(path, draft)
        return result(0, [claim], [], artifacts={path.name: digest(path)})

    def run_trial(self, code):
        data = qualify(self.args)
        self.assertEqual(read(self.args.out / "qualification.json"), data)
        self.assertEqual(data["exit_code"], code, data)
        if code:
            self.assertTrue(data["diagnostics"])
            self.assertNotIn("sha256", data)
        return data

    def test_equal_export_receipts_verify_each_log_without_mutating_claims(self):
        self.export = True
        data = self.run_trial(0)
        self.assertEqual(data["status"], "qualified")
        self.assertEqual([r["path"] for r in data["runs"]], ["first", "repeat"])
        self.assertEqual([r["sha256"] for r in data["runs"]], [data["sha256"]] * 2)
        self.assertNotEqual(*[c["subject"]["export"]["lean_log_sha256"] for c in self.calls])
        self.assertEqual(data["properties"][0]["assumptions"], ["bounded inputs"])
        self.args.expect = data["sha256"]
        self.args.out = self.root / "independent"
        self.run_trial(0)
        with self.assertRaises(FileExistsError):
            qualify(self.args)

    def test_invalid_or_different_pin(self):
        self.args.expect = "A" * 64
        with self.assertRaises(CheckError):
            qualify(self.args)
        self.check.assert_not_called()
        self.args.expect = "0" * 64
        self.assertEqual(len(self.run_trial(4)["runs"]), 2)

    def test_draft_and_claim_changes(self):
        for name, edit in [
            ("model", lambda d, c: d["inputs"].update(model="other")),
            ("assumption", lambda d, c: c["assumptions"].append("different")),
            ("proof", lambda d, c: c["subject"].update(implementation="other")),
        ]:
            with self.subTest(name=name):
                self.args.out = self.root / name
                self.change = edit
                self.assertIn("qualification_receipt_mismatch", self.run_trial(4)["diagnostics"])

    def test_inconsistent_results_cannot_qualify(self):
        self.export = True
        for name, edit in [
            ("log", lambda d, c: c["subject"]["export"].update(lean_log_sha256="wrong")),
            ("certificate", lambda d, c: c["subject"].pop("export")),
            ("scopes", lambda d, c: c["requested"].pop()),
            ("missing", lambda d, c: d.pop("missing")),
            ("identity", lambda d, c: c.update(id="other")),
        ]:
            with self.subTest(name=name):
                self.args.out = self.root / name
                self.change = edit
                self.assertIn(name, self.run_trial(2)["diagnostics"][0])

    def test_incomplete_binding_and_claim_diagnostics(self):
        self.change = lambda d, c: d["missing"].append("independent signature required")
        self.assertIn("independent signature required", self.run_trial(3)["diagnostics"])
        self.args.out = self.root / "incomplete"
        self.check.side_effect = None
        self.check.return_value = result(3, [dict(id="rule", missing=["extracted_source"])], [])
        data = self.run_trial(3)
        self.assertEqual(data["diagnostics"], ["rule: extracted_source"])
        self.assertEqual(len(data["runs"]), 1)

    def test_nonzero_and_tool_errors_are_preserved(self):
        self.check.side_effect = [result(1, [dict(id="rule", missing=[], counterexample={})], []),
                                  result(4, [], ["statement_lock_mismatch"]), CheckError("unknown package")]
        for code in (1, 4, 2):
            self.args.out = self.root / str(code)
            self.assertEqual(self.run_trial(code)["runs"][0]["exit_code"], code)


if __name__ == "__main__":
    unittest.main()
