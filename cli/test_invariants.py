"""Portable controls for scalar initialization and preservation obligations."""
import unittest

from srbl_core.automatic import propose
from srbl_core.execution import CheckError
from srbl_core.invariants import compile_invariant
from srbl_core.judge import judge


def method(name, kind="u32", **args):
    return dict(name=name, outputs=[kind],
                inputs=[dict(name=n, type=t) for n, t in args.items()])


class ScalarInvariants(unittest.TestCase):
    def setUp(self):
        self.prop = dict(id="bound", kind="invariant", description="At most 100",
                         initializers=["init"], transitions={"step": "state"},
                         predicate={"max": 100})
        self.abi = dict(init=method("init"), step=method("step", limit="u32", state="u32"))

    def test_driver_and_judge(self):
        rules = compile_invariant(self.prop, self.abi)
        self.assertEqual(rules.keys(), self.abi.keys())
        for ep, (rule,) in rules.items():
            meta = rule["invariant"]
            self.assertEqual(meta["phase"], "initialization" if ep == "init" else "preservation")
            self.assertEqual(meta["state_input"], self.prop["transitions"].get(ep))
            self.assertEqual((meta["min"], meta["max"]), (0, 100))
            root = f"contract.{ep}"
            prop, _, signature, _ = propose("", self.abi[ep], root, rule)
            self.assertEqual(judge(signature, root, name=prop["theorem"]), [])
        self.assertEqual(rules["init"][0]["proposition"],
                         "∀ (env : soroban_sdk.env.Env), {root} env ⦃ r => r.val ≤ 100 ⦄")
        self.assertTrue(rules["step"][0]["proposition"].endswith(
            "arg1.val ≤ 100 → {root} env arg0 arg1 ⦃ r => r.val ≤ 100 ⦄"))

    def test_signed_and_without_env(self):
        abi = dict(init=method("init", "i64"), step=method("step", "i64", state="i64", flip="bool"))
        prop = dict(self.prop, without_env=["init", "step"], predicate={"min": -7, "max": 12})
        rules = compile_invariant(prop, abi)
        self.assertEqual(rules["init"][0]["proposition"], "{root} ⦃ r => -7 ≤ r.val ∧ r.val ≤ 12 ⦄")
        self.assertEqual(rules["step"][0]["proposition"],
                         "∀ (arg0 : Std.I64) (arg1 : Bool), -7 ≤ arg0.val → arg0.val ≤ 12 → "
                         "{root} arg0 arg1 ⦃ r => -7 ≤ r.val ∧ r.val ≤ 12 ⦄")

    def test_multiple_paths_and_singleton(self):
        abi = dict(self.abi, reset=method("reset"), clamp=method("clamp", current="u32"))
        prop = dict(self.prop, initializers=["reset", "init"], predicate={"max": 0},
                    transitions={"step": "state", "clamp": "current"})
        rules = compile_invariant(prop, abi)
        self.assertEqual(rules.keys(), abi.keys())
        for ep, (rule,) in rules.items():
            self.assertEqual(rule["invariant"]["initializers"], ["init", "reset"])
            self.assertEqual(rule["invariant"]["transitions"], ["clamp", "step"])
            self.assertEqual(rule["invariant"]["endpoint"], ep)
            self.assertIn("r.val = 0", rule["proposition"])

    def test_names_are_data(self):
        name = "state) → False"
        self.abi["step"]["inputs"][1]["name"] = name
        self.prop["transitions"]["step"] = name
        rule = compile_invariant(self.prop, self.abi)["step"][0]
        self.assertNotIn(name, rule["proposition"])
        self.assertIn("arg1.val ≤ 100", rule["proposition"])

    def test_reject_invalid_bounds(self):
        for pred in (None, {}, {"max": True}, {"min": -1}, {"max": 2**32},
                     {"min": 0}, {"max": 2**32 - 1}, {"max": 5, "min": 6}, {"eq": 2}):
            with self.subTest(pred=pred), self.assertRaises(CheckError):
                compile_invariant(dict(self.prop, predicate=pred), self.abi)

    def test_reject_bad_partition_and_fields(self):
        for patch in (dict(initializers=[]), dict(initializers=["init", "init"]),
                      dict(initializers=["init", "step"]), dict(transitions={}),
                      dict(transitions={"step": "other"}), dict(without_env=["absent"]),
                      dict(locked=1), dict(extra=True)):
            with self.subTest(patch=patch), self.assertRaises(CheckError):
                compile_invariant(dict(self.prop, **patch), self.abi)
        with self.assertRaises(CheckError):
            compile_invariant(self.prop, dict(self.abi, forgotten=method("forgotten")))

    def test_reject_invalid_abi(self):
        for step in (method("step", "i32", state="i32"), method("step", state="i32"),
                     method("step", state="u32", arg={"vec": "u32"}), method("other"),
                     dict(self.abi["step"], outputs=[]), dict(self.abi["step"], outputs=["u32", "u32"]),
                     dict(self.abi["step"], inputs=[dict(name="state", type="u32")] * 2)):
            with self.subTest(step=step), self.assertRaises(CheckError):
                compile_invariant(self.prop, dict(self.abi, step=step))


if __name__ == "__main__":
    unittest.main()
