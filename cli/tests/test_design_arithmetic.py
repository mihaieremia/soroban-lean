"""Named design rules must agree with the arithmetic template's ABI and domain."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from srbl_core.automatic import propose
from srbl_core.design import infer
from srbl_core.spec_input import compile_spec


EXAMPLES = Path(__file__).resolve().parents[2] / "tests/design"
PAIR = {"tuple": {"value_types": ["u32", "u32"]}}


def method(name, first, second, result="u32"):
    inputs = [dict(name=arg, type="u32") for arg in (first, second)]
    return dict(name=name, abi=dict(name=name, inputs=inputs, outputs=[result]))


class ArithmeticDesign(unittest.TestCase):
    def generate(self, source, methods=None, *, scan=True):
        endpoints = methods or [method("quote", "amount", "rate", PAIR)]
        data = dict(status="completed", packages={"percentage-fee": dict(status="discovered", endpoints=endpoints)})
        with TemporaryDirectory() as tmp:
            root = Path(tmp)
            document, inventory = root / "DESIGN.md", root / "scan.json"
            document.write_text(source)
            inventory.write_text(json.dumps(data))
            report = infer(document, root / "out", inventory if scan else None)
            spec = json.loads((root / "out/spec.json").read_text())
            rules, _ = compile_spec(spec, data)
            return report, {ep: rows for (_, ep), rows in rules.items()}

    def assert_blocked(self, source, methods=None, *, scan=True):
        report, rules = self.generate(source, methods, scan=scan)
        self.assertEqual(report["exit_code"], 3)
        self.assertEqual(report["drafted"], 0)
        self.assertTrue(all("unsupported" in r for rows in rules.values() for r in rows))

    def test_rounding_templates(self):
        for rounding in ("floor", "ceiling"):
            with self.subTest(rounding=rounding):
                source = (EXAMPLES / f"fee-{rounding}.md").read_text()
                report, rules = self.generate(source)
                self.assertEqual(report["exit_code"], 0)
                rule, = rules["quote"]
                self.assertEqual(rule["operation"], f"fee-{rounding}")
                self.assertEqual(rule["denominator"], 10000)
                abi = method("quote", "amount", "rate", PAIR)["abi"]
                _, goal, signature, _ = propose("", abi, "Payment.quote", rule)
                self.assertIn("rate.val ≤ 10000 →", signature)
                self.assertIn("net.val + charged.val = amount.val", signature)
                self.assertEqual("+ 9999" in signature, rounding == "ceiling")
                self.assertIn(report["document_sha256"], goal["source"])

    def test_existing_wrapped_policy(self):
        source = (EXAMPLES.parent / "fixtures/rounded/policy.md").read_text()
        for word, operation in (("down", "fee-floor"), ("up", "fee-ceiling")):
            doc = source.replace("down", word)
            report, rules = self.generate(doc)
            self.assertEqual(report["exit_code"], 0)
            citation, = report["citations"]
            self.assertEqual(citation["quote"], doc.rstrip())
            self.assertEqual(citation["end_line"], len(doc.splitlines()))
            self.assertEqual(rules["quote"][0]["operation"], operation)
        self.assert_blocked(source.replace("at most 10000", "at most 20000"))
        self.assert_blocked(source.replace("must equal amount", "must not equal amount"))
        self.assert_blocked(source + "Only for accounts with no waiting period.")

    def test_exact_fee_domain(self):
        source = (EXAMPLES / "fee-ceiling.md").read_text()
        for change in (("10000", "1"), ("10000", "4294967296"), ("10000", "010000"),
                       ("<= 10000", "<= 9999"), ("<= 10000", "< 10000"), (" for rate <= 10000", ""),
                       ("rate <=", "amount <="), ("net, charge", "charge, net"),
                       (" totaling amount", ""), ("ceiling", "nearest"), ("must return", "must not return"),
                       ("<= 10000.", "<= 10000 unless disabled.")):
            with self.subTest(change=change):
                self.assert_blocked(source.replace(*change))
        for denominator in (2, 4294967295):
            report, rules = self.generate(source.replace("10000", str(denominator)))
            self.assertEqual(report["exit_code"], 0)
            self.assertEqual(rules["quote"][0]["denominator"], denominator)

    def test_fee_abi(self):
        source = (EXAMPLES / "fee-floor.md").read_text()
        self.assert_blocked(source, scan=False)
        wide = method("quote", "amount", "rate", PAIR)
        wide["abi"]["inputs"][1]["type"] = "u64"
        for ep in (wide, method("quote", "rate", "amount", PAIR), method("quote", "amount", "rate"),
                   method("quote", "amount", "charge", PAIR),
                   method("quote", "amount", "rate", {"tuple": {"value_types": ["u32", "u64"]}})):
            with self.subTest(ep=ep):
                self.assert_blocked(source, [ep])

    def test_named_arithmetic(self):
        endpoints = [method("total", "left", "right"), method("cost", "price", "units"),
                     method("spend", "balance", "cost")]
        report, rules = self.generate((EXAMPLES / "arithmetic.md").read_text(), endpoints)
        self.assertEqual(report["drafted"], 3)
        expected = [("add", "x.val + y.val"), ("mul", "x.val * y.val"), ("sub", "y.val ≤ x.val")]
        for ep, (op, term) in zip(endpoints, expected):
            name = ep["name"]
            rule, = rules[name]
            self.assertEqual(rule["operation"], op)
            _, _, signature, _ = propose("", ep["abi"], "Payment." + name, rule)
            self.assertIn(term, signature)
            self.assertIn(" →", signature)

    def test_arithmetic_does_not_weaken_domains(self):
        methods = [method("spend", "balance", "cost")]
        for change in ("balance minus cost", "cost minus balance when balance <= cost",
                       "balance minus cost when balance <= cost", "balance minus cost when cost < balance",
                       "balance + cost", "the sum of balance and cost", "the product of balance and cost",
                       "balance times cost when the result fits in u64", "balance plus cost if safe",
                       "balance + balance when the result fits in u32", "balance * rate when the result fits in u32"):
            with self.subTest(change=change):
                self.assert_blocked(f"spend returns {change}.", methods)
        self.assert_blocked("spend returns balance minus cost when cost <= balance.",
                            [method("spend", "balance", "cost", "u64")])

    def test_explicit_bounds(self):
        examples = {"left + right when the result fits in u32": "add",
                    "left times right when the result fits in u32": "mul",
                    "left - right when right ≤ left": "sub",
                    "left minus right when left is at least right": "sub"}
        for claim, operation in examples.items():
            report, rules = self.generate("compute returns " + claim, [method("compute", "left", "right")])
            self.assertEqual(report["open"], 0)
            self.assertEqual(rules["compute"][0]["operation"], operation)
