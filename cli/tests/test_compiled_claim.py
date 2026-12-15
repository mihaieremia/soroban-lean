"""Negative controls for direct repository-to-Wasm claim transfer."""
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import compiled_claim as c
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
        self.assertEqual(c.candidate(typed), (0, 1))
        self.assertEqual(c.candidate(c.formula.parse("add", native=True)), (0, 0))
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

    def test_guard_family_requires_proved_compiled_claims(self):
        partial = [dict(status="open")]
        self.assertEqual(c.check_domains(partial, Path("."))["status"], "open")
        mixed = [dict(status="proved_under_assumptions", binding=dict(wasm=k)) for k in ("a", "b")]
        with self.assertRaises(c.CheckError):
            c.check_domains(mixed, Path("."))
        with self.assertRaises(c.CheckError):
            c.domain_proof([])
        text = c.domain_proof([["P", "Q"], ["R"]])
        self.assertIn("((P) ∧ (Q)) ∨ ((R))", text)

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


if __name__ == "__main__" and os.environ.get("SRBL_E2E") == "1":
    class DomainReplay(unittest.TestCase):
        def test_exhaustive_and_missing_zero(self):
            with tempfile.TemporaryDirectory() as work:
                source = Path(work) / "Domains.lean"
                log = Path(work) / "Domains.log"
                guards = [["(a1.val : Int) ≠ 0"], ["(a1.val : Int) = 0"]]
                for family in (guards, [[]]):
                    source.write_text(c.domain_proof(family))
                    c.run(["lake", "env", "lean", source], c.ROOT / "aeneas-bridge", log, timeout=120)
                    self.assertIn("input_coverage", c.statement_hashes(log, ["input_coverage"]))
                source.write_text(c.domain_proof(guards, [(0, 1), (0, 0)]))
                c.run(["lake", "env", "lean", source], c.ROOT / "aeneas-bridge", log, timeout=120)
                c.statement_hashes(log, ["input_coverage", "guard_inhabited_0", "guard_inhabited_1"])
                # Complete union, but the second case is contradictory.
                source.write_text(c.domain_proof([[], guards[0] + guards[1]], [(0, 0), (0, 1)]))
                with self.assertRaises(c.CheckError):
                    c.run(["lake", "env", "lean", source], c.ROOT / "aeneas-bridge", log, timeout=120)
                self.assertIn("error", log.read_text())
                for pair in (None, (-1, 0), (2**32, 0)):
                    with self.assertRaises(c.CheckError):
                        c.domain_proof([[]], [pair])
                source.write_text(c.domain_proof(guards[:1]))
                with self.assertRaises(c.CheckError):
                    c.run(["lake", "env", "lean", source], c.ROOT / "aeneas-bridge", log, timeout=120)
                self.assertIn("error:", log.read_text())


if __name__ == "__main__":
    unittest.main()
