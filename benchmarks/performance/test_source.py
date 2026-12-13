"""Portable controls for the benchmark acceptance rule."""
from copy import deepcopy
import unittest

from benchmarks.performance.source import check


class EvidenceTests(unittest.TestCase):
    def setUp(self):
        proof = dict(status="proved_under_assumptions", replay="passed", root="market.f",
                     statement_sha256="statement", proof_sha256="proof", frozen_sha256="claim")
        self.report = dict(inputs={}, status="satisfied", exit_code=0, provider={"requests": 0},
                           coverage={}, assumptions=[], mode="offline", obligations=[
                               dict(id="cap", status="proved", replay="passed", checks=[proof])])

    def test_hash_covers_proof_context(self):
        before = check(self.report, {"cap"})
        self.report["assumptions"].append("different premise")
        self.assertNotEqual(before, check(self.report, {"cap"}))
        self.report["assumptions"].clear()
        self.report["obligations"][0]["checks"][0]["statement_sha256"] = "weaker"
        self.assertNotEqual(before, check(self.report, {"cap"}))

    def test_partial_or_unchecked_trials_are_rejected(self):
        for key, value in (("replay", "failed"), ("status", "open"), ("checks", [])):
            with self.subTest(key=key):
                trial = deepcopy(self.report)
                trial["obligations"][0][key] = value
                with self.assertRaises(ValueError):
                    check(trial, {"cap"})
        with self.assertRaises(ValueError):
            check(self.report, {"cap", "fee"})
        self.report["provider"]["requests"] = 1
        with self.assertRaises(ValueError):
            check(self.report, {"cap"})
