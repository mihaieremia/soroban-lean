"""Portable controls for compiler diagnostics passed to the draft author."""
from copy import deepcopy
import json
import unittest

from srbl_core.execution import CheckError
from srbl_core.hybrid_review import _compile
from srbl_core.predicate_feedback import diagnose


ABI = dict(name="audit", inputs=[dict(name="first", type="u32"), dict(name="second", type="u32")],
           outputs=["u32"])
RESULT = {"result": True}
FIRST = {"arg": "first"}
PROP = {"eq": [FIRST, RESULT]}


def proposal(predicate):
    return dict(predicate=predicate, domain="all", assumptions=[])


class PredicateFeedback(unittest.TestCase):
    def rejected(self, predicate, abi=ABI):
        original = deepcopy(predicate)
        with self.assertRaises(CheckError) as rejection:
            _compile(predicate, abi)
        result = diagnose(proposal(predicate), abi, rejection.exception)
        self.assertEqual(predicate, original)
        self.assertLess(len(json.dumps(result)), 1024)
        return result

    def test_nested_sort_locates_operand(self):
        rhs = {"add": [FIRST, {"lt": [FIRST, 1]}]}
        result = self.rejected(dict(typed=dict(ensures=[PROP, {"eq": [RESULT, rhs]}])))
        self.assertEqual(result["path"], "/predicate/typed/ensures/1/eq/1/add/1")
        self.assertEqual(result["expected"], "int")
        self.assertEqual(result["found"], "prop")
        self.assertTrue(result["retryable"])

    def test_comparison_and_quantifier(self):
        bad = self.rejected(dict(typed=dict(ensures=[{"eq": [RESULT, False]}])))
        self.assertEqual(bad["found"], ["int", "prop"])
        vector = dict(ABI, inputs=[dict(name="pages", type={"vec": {"element_type": "u32"}})])
        expr = {"forall": {"in": {"arg": "pages"}, "as": "n", "where": {"le": [{"var": "m"}, RESULT]}}}
        issue = self.rejected(dict(typed=dict(ensures=[expr])), vector)
        self.assertEqual(issue["code"], "binding")
        self.assertEqual(issue["path"], "/predicate/typed/ensures/0/forall/where/le/0")

    def test_precise_guard_and_result_checks(self):
        bounds = {"and": [{"ge": [FIRST, 10]}, {"lt": [FIRST, 5]}]}
        issue = self.rejected(dict(typed=dict(requires=[bounds], ensures=[PROP])))
        self.assertEqual(issue["code"], "empty_domain")
        self.assertEqual(issue["path"], "/predicate/typed/requires/0/and/1")
        for rule, code in [(dict(requires=[PROP], ensures=[PROP]), "result_in_guard"),
                           (dict(ensures=[{"eq": [FIRST, 1]}]), "unused_result"),
                           (dict(ensures=[{"eq": [RESULT, RESULT]}]), "vacuous"),
                           (dict(ensures=[{"eq": [RESULT, {"div": [FIRST, 0]}]}]), "divisor"),
                           (dict(fails="unknown"), "failure")]:
            with self.subTest(code=code):
                self.assertEqual(self.rejected(dict(typed=rule))["code"], code)

    def test_domains_come_from_actual_compiler(self):
        error = CheckError("proposal domain disagrees with compiled rule")
        for rule, expected in [(dict(operation="expr", formula="add(y,x)"), "representable"),
                               (dict(operation="min"), "all"),
                               (dict(typed=dict(requires=[{"le": [FIRST, 5]}], ensures=[PROP])), "requires")]:
            issue = diagnose(dict(proposal(rule), domain="wrong"), ABI, error)
            self.assertEqual(issue["expected"], expected)
            self.assertEqual(issue["path"], "/domain")
        self.assertEqual(self.rejected(dict(operation="expr", formula="add(y,4294967296)"))["code"], "formula")
        self.assertEqual(self.rejected(dict(operation="fee-floor", denominator=0))["code"], "denominator")

    def test_no_disclosure_and_no_rewriting_frozen_intent(self):
        for expression in ({"arg": "PRIVATE"}, {"PRIVATE": [FIRST, RESULT]}):
            rejected = self.rejected(dict(typed=dict(ensures=[expression])))
            self.assertNotIn("PRIVATE", json.dumps(rejected))
        for message in ("claim conflicts with deterministic interpretation",
                        "proposal changes an existing predicate", "PRIVATE"):
            rejection = diagnose(proposal(dict(operation="min")), ABI, CheckError(message))
            self.assertFalse(rejection["retryable"])
            self.assertNotIn("PRIVATE", json.dumps(rejection))
        self.assertFalse(diagnose(proposal(None), ABI, CheckError("abstained"))["retryable"])
        self.assertFalse(self.rejected(dict(typed=dict(ensures=[PROP])), dict(ABI, outputs=["address"]))["retryable"])

    def test_repair_does_not_authorize_new_assumptions(self):
        candidate = proposal(dict(operation="sub"))
        issue = diagnose(dict(candidate, assumptions=["PRIVATE"]), ABI, CheckError("proposal adds assumptions"))
        self.assertEqual(issue["expected"], [])
        self.assertNotIn("PRIVATE", json.dumps(issue))
        total = diagnose(candidate, ABI, CheckError("proposal narrows an explicit total domain"))
        self.assertEqual(total["code"], "total_domain")
        self.assertTrue(total["retryable"])
