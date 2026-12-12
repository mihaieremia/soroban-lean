import unittest

from benchmarks.evals.run import CASES, refutation, score


class ArithmeticPanel(unittest.TestCase):
    def test_denominator_and_witnesses(self):
        self.assertEqual(len(CASES), 14)
        self.assertEqual(len(set(c[0] for c in CASES)), 14)
        for case in CASES[2:]:
            self.assertNotIn(case[3:5], [(100, 20), (100, 120), (0, 5)])
            self.assertIn("¬ FeeSplitProof.split_exact_fee", refutation(case))
        with self.assertRaisesRegex(ValueError, "incorrect expected witness"):
            refutation(("typo", "", "", 13, 5, 8, 5))

    def test_missing_and_unproved_cases(self):
        rows = [dict(id=case[0], expected=outcome, actual=outcome)
                for case, outcome in zip(CASES, ["proved", "open"] + ["refuted"] * 12, strict=True)]
        with self.assertRaisesRegex(ValueError, "incomplete"):
            score(rows[:-1])
        for actual in ("open", "error", "proved"):
            rows[-1]["actual"] = actual
            report = score(rows)
            self.assertEqual(report["seeded"], 12)
            self.assertEqual(report["refuted"], 11)
            self.assertEqual(report["unexpected"], ["zero-pair"])
            self.assertEqual(report["exit_code"], 1)
