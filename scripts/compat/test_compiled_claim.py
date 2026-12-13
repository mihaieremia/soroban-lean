"""Negative controls for direct repository-to-Wasm claim transfer."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import compiled_claim as c
from srbl_core.typed_rule import compile_parts


class Claims(unittest.TestCase):
    def test_domain_and_method_are_preserved(self):
        expr = c.formula.parse("add", native=True)
        proof = c.generate("quota.Policy.add", "add", expr)
        self.assertIn("ScalarRule.exact () x y h0", proof)
        self.assertIn("h0 : " + expr.conditions[0], proof)
        self.assertIn('invoke artifact "add"', proof)
        self.assertIn("WP.spec_and required ok", proof)
        for method in ["quota.Policy.sub", "bad name.add", "x; y.add"]:
            with self.assertRaises(c.CheckError):
                c.generate(method, "add", expr)

    def test_typed_transfer_keeps_guards_and_outcomes(self):
        names = ("demand", "limit")
        abi = dict(inputs=[dict(name=n, type="u32") for n in names], outputs=["u32"])
        limit = {"arg": "limit"}
        rule = dict(requires=[{"ne": [limit, 0]}],
                    ensures=[{"le": [{"result": True}, limit]}, {"ge": [{"result": True}, 0]}])
        typed = c.Typed(rule, names, compile_parts(rule, abi))
        proof = c.generate("quota.Policy.cap", "cap", typed)
        self.assertIn("SourceRule.selected () a0 a1 h0", proof)
        self.assertIn(typed.parts["postcondition"], proof)
        self.assertIn(typed.parts["conditions"][0], proof)
        self.assertFalse(typed.holds(rule["requires"], 4, 0))
        self.assertFalse(typed.holds(rule["ensures"], 4, 3, 4))
        self.assertTrue(typed.holds(rule["ensures"], 4, 3, 3))
        failed = dict(requires=[{"eq": [limit, 0]}], fails="divisionByZero")
        proof = c.generate("quota.Policy.div", "div", c.Typed(failed, names, compile_parts(failed, abi)))
        self.assertIn("some .trap ∧ trapReason code0 = .divisionByZero", proof)
        self.assertIn("Result.fail_injective", proof)

    def test_batch_keeps_gaps_and_unresolved_endpoints(self):
        receipt = dict(repository=dict(inventory=["p::pay", "p::read", "p::unused"]),
                       obligations=[dict(entrypoints=["p::pay", "p::read"], id="a"),
                                    dict(entrypoints=["p::read"], id="b"),
                                    dict(entrypoints=[], id="c")], exit_code=0, sha256="receipt")

        def verify(folder, out, target, claim):
            if claim == "b":
                raise c.CheckError("unsupported operation")
            return dict(status="proved_under_assumptions", binding={}, statements={})

        with tempfile.TemporaryDirectory() as work, patch.object(c.hybrid, "_receipt", return_value=receipt), \
                patch.object(c, "verify", side_effect=verify):
            report = c.batch(Path(work), Path(work))
        self.assertEqual(report["status"], "incomplete")
        self.assertEqual(report["endpoints_with_all_compiled_claims"], ["p::pay"])
        self.assertEqual([x["status"] for x in report["claims"][-3:]], ["open", "open", "no_requirement"])
        self.assertEqual(report["host_correspondence"], "open")

    def test_empty_inventory_cannot_pass(self):
        receipt = dict(repository=dict(inventory=[]), obligations=[], exit_code=0, sha256="receipt")
        with patch.object(c.hybrid, "_receipt", return_value=receipt):
            self.assertEqual(c.batch(Path("."), Path("."))["status"], "incomplete")


if __name__ == "__main__":
    unittest.main()
