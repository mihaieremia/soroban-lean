"""Portable controls and optional Lean proofs for typed requirements."""
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError, run
from srbl_core.judge import judge
from srbl_core.spec_input import compile_spec
from srbl_core.typed_rule import compile_rule


def abi(output="u32", **args):
    return dict(name="endpoint", inputs=[dict(name=k, type=v) for k, v in args.items()], outputs=[output])


VEC = {"vec": {"element_type": "u32"}}
MAP = {"map": {"key_type": "u32", "value_type": "u32"}}
OPTION = {"option": {"value_type": "u32"}}
PAIR = {"tuple": {"value_types": ["u32", "u32"]}}
R = {"result": True}
X = {"arg": "x"}
V = {"var": "item"}
U = abi(x="u32")
BALANCE = dict(ensures=[{"eq": [{"add": [{"new": 0}, {"new": 1}]},
                                {"add": [{"old": "x"}, {"old": "y"}]}]}])
MEMBER = dict(ensures=[{"exists": {"in": R, "as": "item", "where": {"eq": [V, X]}}}])
KEYS = dict(ensures=[{"forall": {"in": X, "as": "item", "where": {"le": [R, {"key": V}]}}}])


class TypedRules(unittest.TestCase):
    def test_variable_divisor_must_be_guarded_positive(self):
        y = {"arg": "y"}
        for op in ("div", "mod"):
            ensures = [{"eq": [R, {op: [X, y]}]}]
            for guard in ({"gt": [y, 0]}, {"lt": [0, y]}, {"ge": [y, 1]}, {"ne": [y, 0]}):
                rule = dict(requires=[guard], ensures=ensures)
                self.assertIn("a1.val", compile_rule(rule, abi(x="u32", y="u32"))["proposition"])
            for guard in ({"ge": [y, 0]}, {"ne": [X, 0]}, {"or": [{"gt": [y, 0]}, True]},
                          {"implies": [{"eq": [X, 0]}, {"ne": [y, 0]}]}):
                with self.assertRaisesRegex(CheckError, "guarded positive"):
                    compile_rule(dict(requires=[guard], ensures=ensures), abi(x="u32", y="u32"))
            with self.assertRaisesRegex(CheckError, "guarded positive"):
                compile_rule(dict(requires=[{"ne": [y, 0]}], ensures=ensures), abi(x="i32", y="i32"))

    def test_scoped_spec(self):
        ep = dict(name="endpoint", abi=U)
        scan = dict(packages={"p": dict(endpoints=[ep])})
        prop = dict(id="return", description="Return x", typed={"ensures": [{"eq": [R, X]}]})
        spec = dict(format="srbl-spec-v1", properties=[prop])
        choices, _ = compile_spec(spec, scan)
        rule, = choices["p", "endpoint"]
        self.assertIn("{root} env a0", rule["proposition"])
        self.assertTrue(rule["locked"])
        with self.assertRaises(CheckError):
            compile_spec(dict(spec, properties=[dict(prop, operation="add")]), scan)
        # Selector matching a second package must be type-checked again.
        scan["packages"]["q"] = dict(endpoints=[dict(ep, abi=abi(y="u32"))])
        with self.assertRaises(CheckError):
            compile_spec(spec, scan)

    def test_math_and_observations(self):
        claim = compile_rule(BALANCE, abi(PAIR, x="u32", y="u32"))["proposition"]
        self.assertIn("(r.1.val : Int) + (r.2.val : Int)", claim)
        self.assertEqual(judge(claim.replace("{root}", "Contract.foo"), "Contract.foo"), [])
        signed = {"eq": [R, {"sub": [X, 2]}]}
        rule = dict(requires=[{"ge": [X, -2]}], ensures=[signed])
        self.assertIn("Std.I128", compile_rule(rule, abi("i128", x="i128"))["proposition"])
        panic = compile_rule({"fails": "panic", "requires": [{"lt": [X, 2]}]}, U)
        self.assertIn("→ {root} env a0 = Result.fail .panic", panic["proposition"])

    def test_quantifier_scoping(self):
        self.assertIn("∃ q0 ∈ r", compile_rule(MEMBER, abi(VEC, x="u32"))["proposition"])
        self.assertIn("q0.1.val", compile_rule(KEYS, abi(x=MAP))["proposition"])
        nested = {"forall": {"in": X, "as": "p", "where": {"exists": {
            "in": R, "as": "item", "where": {"eq": [{"var": "p"}, V]}}}}}
        claim = compile_rule(dict(ensures=[nested]), abi("bytes", x="bytes"))["proposition"]
        self.assertIn("q1.val", claim)
        self.assertNotIn("item", claim)
        for bad in (dict(nested["forall"], **{"as": "x"}), dict(nested["forall"], where={"eq": [R, 1]}),
                    dict(nested["forall"], **{"as": "item"}), dict(nested["forall"], **{"in": 1})):
            with self.subTest(bad=bad), self.assertRaises(CheckError):
                compile_rule(dict(ensures=[{"forall": bad}]), abi("bytes", x="bytes"))

    def test_optional_lookup(self):
        for expr in ({"at": [X, -1]}, {"first": X}, {"last": X}):
            claim = compile_rule(dict(ensures=[{"eq": [R, expr]}]), abi(OPTION, x=VEC))
            self.assertIn("⦃ r =>", claim["proposition"])
        with self.assertRaises(CheckError):
            compile_rule(dict(ensures=[{"eq": [R, {"at": [X, True]}]}]), abi(OPTION, x=VEC))

    def test_reject_ill_typed_conditions(self):
        rule = dict(ensures=[{"eq": [R, X]}])
        for bad in ([], {}, {"new": True}, {"arg": "missing"}, {"old": "x"}, {"result": 1},
                    {"new": 1}, {"eq": [R, R]}, {"le": [R, True]}, {"eq": [R, {"len": X}]},
                    {"eq": [R, {"div": [X, 0]}]}, {"eq": [R, {"mod": [X, X]}]},
                    {"eq": [R, V]}, {"eq": [R, {"key": X}]}, {"eq": [X, 0]}, {"eq": [R, 1 << 256]}):
            with self.subTest(bad=bad), self.assertRaises(CheckError):
                compile_rule(dict(ensures=[bad]), U)
        for bad in (dict(rule, fails="panic"), dict(rule, extra=True), dict(ensures=[]),
                    dict(fails="panic\n#check True"), dict(rule, requires=[{"eq": [R, X]}]),
                    dict(rule, requires=[False]), dict(rule, requires=[{"lt": [X, 0]}]),
                    dict(rule, requires=[{"lt": [1, 0]}]),
                    dict(rule, requires=[{"ne": [X, 0]}, {"eq": [X, 0]}]),
                    dict(rule, requires=[{"ge": [X, 2**32]}]),
                    dict(rule, requires=[{"and": [{"lt": [X, 4]}, {"le": [4, X]}]}])):
            with self.subTest(bad=bad), self.assertRaises(CheckError):
                compile_rule(bad, U)

    def test_input_limits(self):
        pred = {"eq": [R, X]}
        deep = pred
        for _ in range(34):
            deep = {"not": deep}
        for expressions in ([deep], [pred] * 200):
            with self.assertRaises(CheckError):
                compile_rule(dict(ensures=expressions), U)
        for malformed in (None, {}, {"inputs": [], "outputs": []}, abi(x=[]),
                          abi(x="u32\n#eval 0"), abi(**{"x\n#eval 0": "u32"}),
                          dict(U, inputs=U["inputs"] * 2)):
            with self.subTest(malformed=malformed), self.assertRaises(CheckError):
                compile_rule(dict(ensures=[pred]), malformed)


if __name__ == "__main__":
    class LeanTests(unittest.TestCase):
        def test_audited_claims(self):
            cases = [
                ("pair", abi(PAIR, x="u32", y="u32"), BALANCE,
                 "(x y : Std.U32) : Result (Std.U32 × Std.U32) := ok (x,y)"),
                ("emit", abi(VEC, x="u32"), MEMBER,
                 "(x : Std.U32) : Result (List Std.U32) := ok [x]"),
                ("panic", U, dict(fails="panic"),
                 "(_ : Std.U32) : Result Std.U32 := fail .panic"),
                ("keys", abi(x=MAP), KEYS,
                 "(_ : List (Std.U32 × Std.U32)) : Result Std.U32 := ok 0#u32"),
                ("index", abi(OPTION, x=VEC, i="u32"),
                 dict(ensures=[{"eq": [R, {"at": [X, {"arg": "i"}]}]}]),
                 "(x : List Std.U32) (i : Std.U32) : Result (Option Std.U32) := ok x[i.val]?"),
            ]
            lines = ["import SorobanCollectionExternals", "open Aeneas Aeneas.Std Result",
                     "abbrev soroban_sdk.env.Env := Unit", "namespace TestRules"]
            for name, signature, predicate, body in cases:
                claim = compile_rule(predicate, signature)["proposition"].replace("{root}", name)
                lines.append(f"def {name} (_ : Unit) {body}")
                lines.append(f"theorem check_{name} : {claim} := by")
                lines.append(f"  intros; simp [{name}, WP.spec_ok] <;> omega")
            lines.extend(["end TestRules", "#assert_module_standard_axioms"])
            with tempfile.TemporaryDirectory() as work:
                source = Path(work) / "Rules.lean"
                source.write_text("\n".join(lines) + "\n")
                run(["lake", "env", "lean", source], Path(__file__).resolve().parents[2] / "aeneas-bridge",
                    timeout=180)
    unittest.main()
