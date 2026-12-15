"""Portable controls for the offline scalar property proposer."""
from pathlib import Path
import operator
import unittest

from srbl_core import formula
from srbl_core.infer import infer

FIXTURES = Path(__file__).resolve().parents[2] / "tests" / "fixtures"


def method(body):
    return "pub fn settle(env: soroban_sdk::Env, paid: u32, cost: u32,) -> u32 {" + body + "}"


class InferTests(unittest.TestCase):
    def test_selects_public_endpoint_and_uses_abi_order(self):
        quota = (FIXTURES / "quota/src/lib.rs").read_text()
        self.assertEqual(infer(quota, "allowed"), {"operation": "min"})
        self.assertEqual(infer(quota.replace("demand >", "demand <"), "allowed"), {"operation": "max"})
        two = quota.replace("#[cfg(test)]", "impl Quota {" + method("cost - paid") + "} #[cfg(test)]")
        self.assertEqual(infer(two, "settle"), {"operation": "expr", "formula": "sub(y,x)"})
        self.assertIsNone(infer(two, "bounded"))
        self.assertIsNone(infer(two + two, "settle"))
        self.assertIsNone(infer(two, "sett"))

    def test_comments_and_strings_never_supply_candidates(self):
        decoy = method("paid + cost")
        for extra in ("// " + decoy + "\n", "/* /* */" + decoy + "*/",
                      'const S: &str = "' + decoy + '";',
                      'const S: &str = r###""#' + decoy + '"###;'):
            with self.subTest(extra=extra):
                self.assertIsNone(infer(extra, "settle"))
                self.assertEqual(infer(extra + method("paid /* * */ - cost"), "settle"), {"operation": "sub"})
        self.assertIsNone(infer("macro_rules! make { () => { " + decoy + " } }", "settle"))
        self.assertIsNone(infer("/* " + decoy, "settle"))

    def test_arithmetic_and_min_max(self):
        for body, op in (("if paid >= cost { paid } else { cost }", "max"),
                         ("if ((paid) <= (cost)) { paid } else { cost }", "min"),
                         ("if cost >= paid { paid } else { cost }", "min"),
                         ("core::cmp::max(cost,paid)", "max"), ("cost.min(paid)", "min"),
                         ("u32::min(paid, cost)", "min"), ("return paid * cost;", "mul"),
                         ("let due: u32 = cost; paid + due", "add")):
            with self.subTest(body=body):
                self.assertEqual(infer(method(body), "settle"), {"operation": op})

    def test_nested_expressions(self):
        for body, text in (
                ("let fee = if cost > paid { paid } else { cost }; fee + paid", "add(min(x,y),x)"),
                ("paid - cost - 1 + cost * 1_000u32", "add(sub(sub(x,y),1),mul(y,1000))"),
                ("(paid + cost) * 2", "mul(add(x,y),2)"),
                ("if (paid + cost) <= 7 { paid } else { 0 }", "ifle(add(x,y),7,x,0)"),
                ("if paid <= cost { cost - paid } else { paid - cost }", "ifle(x,y,sub(y,x),sub(x,y))"),
                ("if paid != cost { let n = 1; n + cost } else { 0 }", "ifeq(x,y,0,add(1,y))"),
                ("if paid > 3 { 3 } else if paid == 0 { cost } else { 1 }", "iflt(3,x,3,ifeq(x,0,y,1))")):
            with self.subTest(body=body):
                candidate = infer(method(body), "settle")
                self.assertEqual(candidate, {"operation": "expr", "formula": text})
                operation = formula.operation("expr", candidate["formula"], None)
                self.assertEqual(formula.parse(operation).text, text)

    def test_comparisons_keep_direction_and_inclusive_boundary(self):
        for token, test in (("<", operator.lt), ("<=", operator.le), (">", operator.gt),
                            (">=", operator.ge), ("==", operator.eq), ("!=", operator.ne)):
            body = "if paid " + token + " cost { 7 } else { 11 }"
            candidate = infer(method(body), "settle")
            operation = formula.operation("expr", candidate["formula"], None)
            for x, y in ((0, 1), (1, 0), (1, 1)):
                with self.subTest(token=token, x=x, y=y):
                    expr = formula.parse(f"{operation}-at-{x}-{y}-0")
                    self.assertEqual(expr.expected, 7 if test(x, y) else 11)

    def test_unsupported_effects_and_domains_declined(self):
        for body in ("env.storage().instance().get(&paid)", "paid.saturating_add(cost)", "paid * cost / 2",
                     "let mut a = cost; a += paid; a", "let a = paid - cost; paid + cost",
                     "let a = paid - cost; if paid >= cost { a } else { 0 }",
                     "let cost = 1; paid + cost", "if paid == cost { return 0; } paid - cost",
                     "paid + cost; 0", "paid + 0xFF", "paid + 4294967296", "0 - 1", "unknown + cost",
                     "paid + " * 16 + "cost", "(" * 600 + "paid + cost" + ")" * 600):
            with self.subTest(body=body):
                self.assertIsNone(infer(method(body), "settle"))

    def test_invalid_signature_declined(self):
        source = method("paid + cost")
        for before, after in (("pub ", ""), ("u32", "i32"), ("cost", "paid"),
                              ("soroban_sdk::Env", "Ledger"), ("paid:", "mut paid:"),
                              ("cost: u32,", ""), ("-> u32", "-> Result<u32, Error>")):
            with self.subTest(after=after):
                self.assertIsNone(infer(source.replace(before, after), "settle"))

    def test_fee_guard_scale_rounding_and_tuple_order(self):
        floor = (FIXTURES / "rounded/src/lib.rs").read_text()
        ceiling = floor.replace("product /", "(product + 9999) /")
        self.assertEqual(infer(floor, "quote"), {"operation": "fee-floor", "denominator": 10000})
        self.assertEqual(infer(ceiling, "quote"), {"operation": "fee-ceiling", "denominator": 10000})
        self.assertEqual(infer(ceiling.replace("9999", "2").replace("10000", "3"), "quote"),
                         {"operation": "fee-ceiling", "denominator": 3})
        for before, after in (("9999", "9998"), ("rate >", "rate >="), ("rate > 10000", "rate > 70"),
                              ("10000", "1"), ("10000", "_10000"), ("10000", "4294967296"),
                              ("u64", "u32"), ("amount", "sum"),
                              ("amount - charge, charge", "charge, amount - charge")):
            with self.subTest(after=after):
                self.assertIsNone(infer(ceiling.replace(before, after), "quote"))
