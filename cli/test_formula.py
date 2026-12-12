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
                     "min(x,y)\n#check Bool", "mul(x,02)", "mul(x,-1)", "mul(x,1 2)",
                     "add(0x10,y)", "add(4294967296,y)", "iflt(x,y,x)", "ifle(x,y,x,y,z)",
                     "ifeq(x,y,x,#eval 0)", "add(x," * 16 + "y" + ")" * 16):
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

    def test_constants_and_domain_witness(self):
        for text, example in (("sub(x,12)", (12, 0, 0)), ("add(x,1)", (0, 0, 1)),
                              ("min(4294967295,y)", (0, 0, 0))):
            op = formula.operation("expr", text, None)
            self.assertEqual(formula.parse(op).example, example)
        with self.assertRaisesRegex(CheckError, "no in-domain witness"):
            formula.operation("expr", "sub(0,1)", None)
        with self.assertRaisesRegex(CheckError, "no in-domain witness"):
            formula.operation("expr", "add(4294967295,1)", None)
        op = formula.operation("expr", "sub(x,12)", None)
        _, goal, signature, proof = formula.rule("M", "C.sum", "sum", op, "policy")
        self.assertIn("Inputs (12, 0)", goal["witness"])
        self.assertIn("refine ⟨12#u32, 0#u32, ?_⟩", signature)
        self.assertIn("C.sum () 12#u32 0#u32", proof)

    def test_observation_supplies_restricted_domain_witness(self):
        text = "add(add(sub(x,13),sub(13,x)),add(sub(y,19),sub(19,y)))"
        with self.assertRaisesRegex(CheckError, "no in-domain witness"):
            formula.operation("expr", text, None)
        op = self.operation(text, 13, 19, 0)
        self.assertEqual(formula.parse(op).example, (13, 19, 0))

    def test_guarded_branch_bounds(self):
        text = "ifle(x,y,sub(y,x),sub(x,y))"
        for x, y in ((1, 2), (2, 1), (2, 2)):
            expr = formula.parse(self.operation(text, x, y, abs(x - y)))
            self.assertEqual(expr.expected, abs(x - y))
            self.assertEqual(expr.conditions, ("((x.val ≤ y.val) → x.val ≤ y.val)",
                                               "(¬ (x.val ≤ y.val) → y.val ≤ x.val)"))
        nested = "iflt(x,1,7,ifeq(x,y,sub(x,1),add(x,1)))"
        for x, y, result in ((0, 2, 7), (2, 2, 1), (2, 1, 3)):
            self.assertEqual(formula.parse(self.operation(nested, x, y, result)).expected, result)
        for text in (nested, "ifeq(add(x,1),0,x,y)"):
            with self.assertRaisesRegex(CheckError, "outside"):
                self.operation(text, 2**32 - 1, 0, 0)

    def test_constant_branch_counterexample(self):
        op = self.operation("ifle(x,y,mul(3,x),add(y,x))", 3, 7, 6)
        pair, expected, actual, body = formula.witness("C.sum", op)
        self.assertEqual((pair, expected, actual), ([3, 7], 9, 6))
        self.assertIn("valid () 3#u32 7#u32 (by scalar_tac) (by scalar_tac)", body)
