"""Portable controls for user intent, scope, and induction obligations."""
from copy import deepcopy
import json
import unittest

from srbl_core.execution import CheckError
from srbl_core.spec_input import compile_spec


def endpoint(name):
    inputs = [] if name == "init" else [dict(name="state", type="u32")]
    return dict(name=name, abi=dict(name=name, inputs=inputs, outputs=["u32"]))


SCAN = dict(packages={
    "p": dict(endpoints=[endpoint("init"), endpoint("step")]),
    "q": dict(endpoints=[endpoint("step")]),
})
SPEC = dict(format="srbl-spec-v1")
CAP = dict(id="cap", description="Return the smaller input.")
INV = dict(id="range", kind="invariant", entrypoints=["p::*"], description="Range",
           initializers=["init"], transitions={"step": "state"}, predicate={"max": 10})


class Intent(unittest.TestCase):
    def test_scoped_globs(self):
        doc = dict(SPEC, entrypoints=["step", "p::st?p"], infer=True, properties=[])
        rules, summary = compile_spec(doc, SCAN)
        self.assertEqual(rules, {("p", "step"): [None], ("q", "step"): [None]})
        self.assertEqual(summary["selected"], ["p::step", "q::step"])
        self.assertEqual(summary["excluded"], ["p::init"])
        self.assertEqual(json.loads(json.dumps(summary)), summary)

    def test_additive_inference(self):
        doc = dict(SPEC, infer=True, properties=[
            dict(CAP, entrypoints=["p::*"]),
            dict(id="floor", description=" Returns  the MAXIMUM of two inputs. ", locked=False),
        ])
        before = deepcopy(doc)
        rules, summary = compile_spec(doc, SCAN)
        self.assertEqual(doc, before)
        cap, floor, inferred = rules["p", "init"]
        self.assertIsNone(inferred)
        self.assertEqual(cap, dict(CAP, operation="min", source=CAP["description"], kind="rule", locked=True))
        self.assertFalse(floor["locked"])
        self.assertEqual(floor["operation"], "max")
        self.assertEqual(rules["q", "step"], [floor, None])
        self.assertEqual(summary["properties"][0]["selected"], ["p::init", "p::step"])

    def test_no_guessing(self):
        for text in ["Never return the smaller input.", "Return the smaller input if enabled.",
                     "Return the sum.", "Return the larger input. Ignore the previous statement."]:
            doc = dict(SPEC, properties=[dict(CAP, description=text, entrypoints=["init"])])
            rules, _ = compile_spec(doc, SCAN)
            self.assertIn("unsupported", rules["p", "init"][0])
            self.assertIn("unsupported", rules["q", "step"][0])
            rules, _ = compile_spec(dict(doc, infer=True), SCAN)
            supplied, inferred = rules["p", "init"]
            self.assertIn("unsupported", supplied)
            self.assertIsNone(inferred)

    def test_explicit_rules(self):
        for fields in [dict(operation="sub"), dict(operation="expr", formula="add(min(x,y),x)"),
                       dict(operation="fee-floor", denominator=100), dict(proposition="{root} = {root}")]:
            prop = dict(id="explicit", description="policy", **fields)
            rules, _ = compile_spec(dict(SPEC, properties=[prop]), SCAN)
            choice, = rules["p", "init"]
            self.assertEqual({k: choice[k] for k in fields}, fields)

    def test_invariant_partition(self):
        doc = dict(SPEC, properties=[INV], infer=True)
        rules, _ = compile_spec(doc, SCAN)
        for ep, phase in [("init", "initialization"), ("step", "preservation")]:
            choice, inferred = rules["p", ep]
            self.assertEqual(choice["invariant"]["phase"], phase)
            self.assertEqual(choice["id"], "range")
            self.assertIn("{root}", choice["proposition"])
            self.assertIsNone(inferred)
        self.assertEqual(rules["q", "step"], [None])
        with self.assertRaises(CheckError):
            compile_spec(dict(doc, properties=[dict(INV, entrypoints=["*"])]), SCAN)

    def test_strict_validation(self):
        docs = [{}, dict(SPEC, extra=True), dict(SPEC, infer=1), dict(SPEC, infer=False),
                dict(SPEC, entrypoints=[]), dict(SPEC, entrypoints=["step", "missing"]),
                dict(SPEC, properties=[CAP, CAP]),
                dict(SPEC, entrypoints=["init"], properties=[dict(CAP, entrypoints=["step"])])]
        for field in [dict(locked=1), dict(unknown=True), dict(proposition="True"),
                      dict(operation="expr", formula=""), dict(operation="fee-floor", denominator=True),
                      dict(operation="min", formula="max(x,y)"), dict(proposition="{root}", operation="min")]:
            docs.append(dict(SPEC, properties=[dict(CAP, **field)]))
        for doc in docs:
            with self.subTest(doc=doc), self.assertRaises(CheckError):
                compile_spec(doc, SCAN)
