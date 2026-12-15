"""Portable controls for exact rules over primitive native SDK methods."""
from pathlib import Path
import re
import unittest

from srbl_core.judge import judge
from srbl_core.simple_rule import simple_rule


ROOT = "example.Example.select"


def candidate(arguments, output, body, *, env=True, root=ROOT, abi=None):
    if abi is None:
        abi = dict(name="select", inputs=[dict(name=n, type=t) for n, t in arguments], outputs=[output])
    args = [f"{n}: {t}" for n, t in arguments]
    if env:
        args.insert(0, "_env: soroban_sdk::Env")
    src = f"pub fn select({', '.join(args)}) -> {output} {{ {body} }}"
    return simple_rule(src, abi, root)


class SimpleRuleTests(unittest.TestCase):
    def test_native_fixture_uses_actual_abi_types(self):
        source = (Path(__file__).resolve().parents[2] / "tests/fixtures/auto/src/lib.rs").read_text()
        methods = re.findall(r"pub fn (\w+)\(([^)]*)\) -> (\w+)", source)
        self.assertEqual(len(methods), 12)
        for name, args, output in methods:
            with self.subTest(name=name):
                inputs = [dict(name=n, type=t) for n, t in re.findall(r"(\w+): (\w+)", args) if t != "Env"]
                abi = dict(name=name, inputs=inputs, outputs=[output])
                root = "quota_policy.Quota." + name
                prop, goal, signature, proof = simple_rule(source, abi, root)
                self.assertEqual(judge(signature, root, name=prop["theorem"]), [])
                self.assertIn("unfold " + root, proof)
                if name == "agree":
                    self.assertIn("(false, false)", goal["witness"])

    def checked(self, *args, **kwargs):
        prop, goal, signature, proof = candidate(*args, **kwargs)
        self.assertEqual(judge(signature, ROOT, name=prop["theorem"]), [])
        self.assertEqual(goal["requires"], ["extracted_source"])
        self.assertEqual(goal["endpoints"], ["select"])
        self.assertIn(signature.split("def ScalarRule.exact : Prop :=")[1].strip(), proof)
        self.assertIn("unfold " + ROOT, proof)
        return signature

    def test_numeric_widths_and_bounds(self):
        for kind in ("i32", "i64", "i128", "u32", "u64", "u128"):
            with self.subTest(kind=kind):
                sig = self.checked([("x", kind)], kind, "x + 1")
                self.assertIn(f"(arg0.val + 1) ≤ Std.{kind.upper()}.max", sig)
                self.assertEqual(".min" in sig, kind.startswith("i"))
                self.assertIn(f"0#{kind}", sig)
        sig = self.checked([("x", "u64")], "u64", "x - 3_000u64")
        self.assertIn("3000 ≤ arg0.val", sig)
        self.assertIn("3000#u64", sig)

    def test_no_env_constants_and_boolean_methods(self):
        sig = self.checked([], "bool", "true", env=False)
        self.assertNotIn("soroban_sdk.env.Env", sig)
        self.assertIn("result = true", sig)
        self.assertIn("result.val = 42", self.checked([], "u32", "return 42;"))
        self.assertIn("result.val = arg0.val", self.checked([("x", "i128")], "i128", "x"))
        for test in ("a && b", "a || b", "!a", "a == b"):
            self.checked([("a", "bool"), ("b", "bool")], "bool", test)

    def test_comparisons_and_conditionals(self):
        args = [("x", "u64"), ("limit", "u64")]
        self.assertIn("decide (arg0.val ≤ arg1.val)", self.checked(args, "bool", "x <= limit"))
        args.append(("other", "i64"))
        sig = self.checked(args, "i64", "if x == limit { 0 } else { other }")
        self.assertIn("then 0 else arg2.val", sig)

    def test_ambiguous_malformed_or_effectful_methods(self):
        args = [("x", "u32")]
        for body in ("x + 4294967296", "x - 1 + 2", "_env.storage()", "x; panic!()", "0xff", "x + y"):
            self.assertIsNone(candidate(args, "u32", body))
        self.assertIsNone(candidate(args, "u32", "x", root="example.select\naxiom oops"))
        self.assertIsNone(candidate(args, "u32", "x", root="example.other"))
        self.assertIsNone(candidate(args, "u32", "x", abi=dict(name="select", inputs=[], outputs=["u32"])))
        self.assertIsNone(candidate(args, "u32", "x", abi=dict(name="select", inputs=[], outputs=[{}])))
