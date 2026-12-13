"""Portable controls for complete, unambiguous method-to-export binding."""
import unittest

from check import generate


class TranslationTest(unittest.TestCase):
    def setUp(self):
        self.row = dict(name="adjust", local=True, public=True, body_available=True, line=4,
                        file="../src/lib.rs", lean_candidates=["example.Contract.adjust"])

    def test_method_binding(self):
        proof, claims = generate(["adjust"], [self.row])
        self.assertIn("example.Contract.adjust env x y", proof)
        self.assertIn('invoke artifact "adjust"', proof)
        self.assertIn("#audit_local_soroban_theorem check0", proof)
        self.assertIn("#assert_module_standard_axioms", proof)
        self.assertEqual(list(claims), ["adjust"])

    def test_checked_outcome(self):
        proof, _ = generate(["adjust"], [self.row])
        self.assertIn("agrees (example.Contract.adjust env x y)", proof)
        self.assertIn("outcome ≠ none", proof)
        self.assertIn("outcome = some .trap ↔ r = .fail reason", proof)
        self.assertIn("(trapReason code0)", proof)
        self.assertIn(".div | .rem => .divisionByZero", proof)
        self.assertIn("_ => .integerOverflow", proof)
        cases = {"add": "addition", "sub": "subtraction", "mul": "multiplication",
                 "div": "division", "rem": "remainder", "shl": "shift_left", "shr": "shift_right"}
        for opcode, lemma in cases.items():
            self.assertIn(f"have : code0 = .{opcode} := by rfl\n      exact {lemma} x y", proof)

    def test_missing_export_evidence(self):
        for names in [[], ["adjust", "another"], ["adjust", "adjust"], ["invalid.name"]]:
            with self.subTest(names=names), self.assertRaises(ValueError):
                generate(names, [self.row])

    def test_ambiguous_or_unavailable(self):
        for rows in [[self.row, self.row], [dict(self.row, body_available=False)],
                     [dict(self.row, local=False)], [dict(self.row, public=False)],
                     [dict(self.row, lean_candidates=["example.other"])],
                     [dict(self.row, lean_candidates=["a.adjust", "b.adjust"])]]:
            with self.subTest(rows=rows), self.assertRaises(ValueError):
                generate(["adjust"], rows)


if __name__ == "__main__":
    unittest.main()
