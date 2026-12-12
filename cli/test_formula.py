"""Portable controls for the owner-selected two-input formula language."""
import json
from pathlib import Path
import tempfile
import unittest

from srbl_core import formula, scalar
from srbl_core.execution import CheckError


class FormulaTests(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        self.obs = Path(work.name) / "trace.json"

    def operation(self, expr, x, y, result):
        self.obs.write_text(json.dumps({"inputs": [x, y], "observed": result}))
        return formula.operation("expr", expr, self.obs)

    def test_domain_checks_every_intermediate(self):
        largest = 2**32 - 1
        for expr, x, y in (("sub(x,y)", 1, 2), ("add(x,y)", largest, 1),
                           ("mul(x,y)", largest, 2), ("min(add(x,y),x)", largest, 1),
                           ("max(sub(x,y),y)", 0, 1), ("mul(sub(x,y),x)", 0, 2)):
            with self.subTest(expr=expr), self.assertRaisesRegex(CheckError, "outside"):
                self.operation(expr, x, y, 0)
        for expr, x, y in (("sub(x,y)", largest, 0), ("add(x,y)", largest - 1, 1), ("mul(x,y)", largest, 1)):
            op = self.operation(expr, x, y, largest)
            self.assertEqual(formula.parse(op).expected, largest)
        op = self.operation("mul(add(x,y),sub(x,y))", 8, 3, 55)
        self.assertEqual(formula.parse(op).conditions, ("(x.val + y.val) ≤ Std.U32.max", "y.val ≤ x.val",
            "((x.val + y.val) * (x.val - y.val)) ≤ Std.U32.max"))

    def test_closed_language(self):
        for expr in ("add", "add(x,z)", "add(x)", "min(x,y,z)", "x", "add(x,y) := True", "x + y",
                     "min(x,y)\n#check Bool", "mul(x,2)", "add(x," * 16 + "y" + ")" * 16):
            with self.subTest(expr=expr), self.assertRaises(CheckError):
                formula.operation("expr", expr, None)
        with self.assertRaises(CheckError):
            formula.operation("add", "min(x,y)", None)
        self.assertFalse(formula.supported("expr-mul-x-z"))
        self.assertFalse(formula.supported("add-at-1-2-3-extra"))

    def test_typed_observation(self):
        for value in (False, 1.5, 2**32, -1):
            with self.assertRaises(CheckError):
                self.operation("add(x,y)", 0, 1, value)
            with self.assertRaises(CheckError):
                self.operation("add(x,y)", value, 0, 0)
        for text in ('{"inputs":[1,2],"observed":0,"observed":3}', '{"inputs":[1],"observed":2}',
                     '{"inputs":[1,2],"observed":0,"expected":3}'):
            self.obs.write_text(text)
            with self.assertRaises(CheckError):
                formula.operation("add", None, self.obs)

    def test_no_trace_search(self):
        self.assertIsNone(formula.witness("C.sum", "add"))
        self.assertIsNone(formula.witness("C.sum", "add-at-2-3-5"))
        inputs, expected, actual, body = formula.witness("C.sum", "add-at-2-3-4")
        self.assertEqual((inputs, expected, actual), ([2, 3], 5, 4))
        self.assertIn("WP.spec_and computed observed", body)
        self.assertIn("C.sum () 2#u32 3#u32", body)

    def rule(self, observed):
        op = self.operation("add(min(x,y), x)", 3, 7, observed)
        root = "Example.Calculator.amount"
        prop, goal, signature, proof = scalar.template("Demo", root, "amount", op, "policy.md")
        file = self.obs.with_name("Signatures.lean")
        file.write_text(signature)
        abi = dict(name="amount", inputs=[dict(type="u32"), dict(type="u32")], outputs=["u32"])
        entry = dict(kind="original", root=root, abi=abi)
        args = (dict(properties=[prop], module="Demo", statement_lock="pinned"), dict(goals=[goal]),
                file, dict(endpoints=dict(amount=entry)))
        return args, proof

    def test_requirement_binding(self):
        args, proof = self.rule(6)
        _, goals, file, _ = args
        signature = file.read_text()
        self.assertIn("((min x.val y.val) + x.val) ≤ Std.U32.max", signature)
        self.assertIn("Example.Calculator.amount () 3#u32 7#u32", proof)
        self.assertEqual(scalar.recognize(*args)["computation"], "Example.Calculator.amount")
        file.write_text(signature.replace("≤ Std.U32.max", "< Std.U32.max"))
        self.assertIsNone(scalar.recognize(*args))
        file.write_text(signature)
        goal, = goals["goals"]
        goal["id"] = goal["id"].replace("-at-3-7-6", "-at-3-7-5")
        self.assertIsNone(scalar.recognize(*args))

    def test_conflicting_observation_is_only_a_refutation_candidate(self):
        args, _ = self.rule(5)
        self.assertIsNone(scalar.recognize(*args))
        self.assertEqual(scalar.recognize(*args, require_lock=False)["computation"], "Example.Calculator.amount")

    def test_candidate_filters_domain_agreement_and_invalid_outputs(self):
        log = "srbl-sample 0 1 1\nsrbl-sample 2 1 1\nsrbl-sample 1 0 4294967296\n"
        self.assertIsNone(formula.candidate("C.sum", "sub", log))
        sample = formula.candidate("C.sum", "sub", log + "srbl-sample 3 2 5\n")
        self.assertEqual(sample[:3], ([3, 2], 1, 5))
