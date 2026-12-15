"""Portable controls for the shared requirement representation."""
from copy import deepcopy
import json
import unittest

from srbl_core import obligations
from srbl_core.execution import CheckError
from srbl_core.spec_input import compile_spec


def endpoint(name, args=("state", "limit"), result="u32"):
    inputs = [dict(name=k, type="u32") for k in args]
    return dict(name=name, abi=dict(name=name, inputs=inputs, outputs=[result] if result else []))


def scan(*endpoints):
    return dict(status="completed", packages={"p": dict(status="discovered", endpoints=list(endpoints))})


SCAN = scan(endpoint("cap"))
JSON = dict(format="srbl-spec-v1", properties=[dict(id="policy", description="Upper bound", operation="min")])
RUST = "pub fn cap(env: Env, state: u32, limit: u32) -> u32 { state.min(limit) }"


class Obligations(unittest.TestCase):
    def test_locked_and_unfamiliar(self):
        text = "# Rules\ncap: Return the smaller input.\ncap: choose the cheaper of the two."
        plan = obligations.collect(SCAN, JSON, text, sources={"p": RUST})
        locked, recognized, unknown = plan["obligations"]
        self.assertEqual(locked["predicate"], recognized["predicate"])
        self.assertEqual(locked["domain"]["conditions"], [])
        self.assertTrue(locked["citation"].startswith("spec#/properties/0 sha256="))
        self.assertTrue(unknown["citation"].startswith("design#L3 sha256="))
        self.assertEqual(unknown["entrypoints"], ["p::cap"])
        self.assertEqual(unknown["status"], "open")
        self.assertTrue(unknown["locked"] and unknown["resolvable"])
        self.assertEqual(json.loads(json.dumps(plan)), plan)
        with self.assertRaises(CheckError):
            obligations.resolve(plan, SCAN, locked["id"], {"operation": "max"})
        resolved = obligations.resolve(plan, SCAN, unknown["id"], {"operation": "min"})
        self.assertEqual(resolved["obligations"][:2], [locked, recognized])
        draft = resolved["obligations"][2]
        self.assertEqual(draft["resolution"]["previous_sha256"], unknown["sha256"])
        self.assertEqual(draft["proof"], "open")
        self.assertEqual(draft["intent"], "unconfirmed")
        self.assertEqual(draft["correspondence"], "open")
        self.assertIsNone(unknown["predicate"])
        with self.assertRaises(CheckError):
            obligations.resolve(resolved, SCAN, draft["id"], {"operation": "max"})
        choices, _ = compile_spec(obligations.to_spec(resolved), SCAN)
        self.assertEqual([r["id"] for r in choices["p", "cap"]], ["policy", "design-L2", "design-L3"])
        for record in resolved["obligations"]:
            single = obligations.to_spec(resolved, record["id"])
            self.assertEqual(single, obligations.to_spec(dict(resolved, obligations=[record])))

    def test_json_prose_and_assisted(self):
        text = "Whenever limit is at most state, succeed and return state minus limit."
        doc = dict(JSON, properties=[dict(id="x", description=text)])
        record, = obligations.collect(SCAN, doc)["obligations"]
        self.assertEqual(record["predicate"], {"operation": "sub"})
        self.assertEqual(record["domain"]["conditions"], ["y.val ≤ x.val"])
        for prose in (text, "Subtract when there is enough."):
            doc["properties"][0]["description"] = prose
            plan = obligations.collect(SCAN, doc, extended=False)
            self.assertTrue(plan["obligations"][0]["resolvable"])
            result = obligations.resolve(plan, SCAN, "x", {"operation": "sub"})
            self.assertEqual(result["obligations"][0]["status"], "ready")
            for bad in ({"proposition": "{root} = {root}"}, {"operation": "x"},
                        {"operation": "max", "id": "renamed"}, {"operation": "fee-floor", "denominator": 10}):
                with self.assertRaises(CheckError):
                    obligations.resolve(plan, SCAN, "x", bad)

    def test_scope_and_id_collisions(self):
        inventory = scan(endpoint("cap"), endpoint("other"))
        prop = dict(JSON["properties"][0], id="design-L1")
        doc = dict(JSON, properties=[prop], entrypoints=["cap"])
        plan = obligations.collect(inventory, doc, "cap returns the larger input.\nother: unknown.")
        first, second, third = plan["obligations"]
        self.assertEqual(first["id"], "design-L1")
        self.assertNotEqual(first["id"], second["id"])
        self.assertFalse(third["resolvable"])
        self.assertEqual(plan["excluded"], ["p::other"])
        choices, _ = compile_spec(obligations.to_spec(plan), inventory)
        self.assertEqual(set(choices), {("p", "cap")})
        self.assertIn("unsupported", choices["p", "cap"][2])
        with self.assertRaises(CheckError):
            obligations.collect(inventory, doc, inferred={"p::other": {"operation": "max"}})

    def test_malformed_and_ambiguous(self):
        with self.assertRaises(CheckError):
            obligations.collect(dict(SCAN, status="incomplete"))
        with self.assertRaises(CheckError):
            obligations.collect(SCAN, dict(JSON, properties=JSON["properties"] * 2))
        inventory = deepcopy(SCAN)
        inventory["packages"]["q"] = inventory["packages"]["p"]
        plan = obligations.collect(inventory, design="cap returns the smaller input.")
        self.assertFalse(any(row["resolvable"] for row in plan["obligations"]))
        self.assertEqual(plan["selected"], ["p::cap", "q::cap"])
        for choice in compile_spec(obligations.to_spec(plan), inventory)[0].values():
            self.assertTrue(all("unsupported" in c for c in choice))

    def test_preserve_unsupported_predicate(self):
        for op, inventory in (("future", SCAN), ("min", scan(endpoint("cap", args=("state",))))):
            spec = dict(JSON, properties=[dict(id="x", operation=op, description="Return the larger input.")])
            report = obligations.collect(inventory, spec)
            row, = report["obligations"]
            self.assertEqual(row["predicate"], {"operation": op})
            self.assertFalse(row["resolvable"])
            self.assertEqual(row["status"], "open")
            with self.assertRaises(CheckError):
                obligations.resolve(report, inventory, "x", {"operation": "max"})

    def test_inference_is_additive(self):
        source = RUST.replace("state.min", "state.max")
        report = obligations.collect(SCAN, dict(JSON, infer=True), sources={"p": source})
        fixed, inferred = report["obligations"]
        self.assertEqual(fixed["predicate"], {"operation": "min"})
        self.assertEqual(inferred["predicate"], {"operation": "max"})
        self.assertEqual(inferred["source"], "inferred")
        self.assertFalse(inferred["locked"])
        self.assertIn("differs", report["diagnostics"][0])
        only_design = obligations.collect(SCAN, design="cap returns the smaller input.", sources={"p": source})
        self.assertEqual(len(only_design["obligations"]), 1)

    def test_missing_inference_still_blocks(self):
        plan = obligations.collect(SCAN, dict(JSON, infer=True))
        supplied, missing = plan["obligations"]
        self.assertEqual(supplied["status"], "ready")
        self.assertEqual(missing["status"], "open")
        choices, _ = compile_spec(obligations.to_spec(plan), SCAN)
        self.assertIn("unsupported", choices["p", "cap"][1])

    def test_changed_inventory(self):
        plan = obligations.collect(SCAN, design="cap: deliver the lower value.")
        for changed in (scan(endpoint("cap"), endpoint("fee")), scan(endpoint("cap", result="u128"))):
            with self.assertRaises(CheckError):
                obligations.resolve(plan, changed, "design-L1", {"operation": "min"})

    def test_effects_and_abi_coverage(self):
        rust = "pub fn set(e: Env, x: u32) { e.storage().instance().set(&LIMIT, &x); }"
        record, = obligations.collect(scan(endpoint("set", ("x",), None)), sources={"p": rust})["obligations"]
        self.assertEqual(record["source"], "abi")
        self.assertFalse(record["resolvable"])
        self.assertEqual(record["effects"]["p::set"]["writes"], ["LIMIT"])
        self.assertEqual(record["effects"]["p::set"]["correspondence"], "open")

    def test_inductive(self):
        inventory = scan(endpoint("init", ("value",)), endpoint("cap"))
        text = "init initializes and cap preserves state at most 10."
        report = obligations.collect(inventory, design=text)
        record, = report["obligations"]
        self.assertEqual(record["kind"], "invariant")
        self.assertEqual(record["status"], "ready")
        rules, _ = compile_spec(obligations.to_spec(report), inventory)
        self.assertEqual(rules["p", "init"][0]["invariant"]["phase"], "initialization")
        self.assertEqual(rules["p", "cap"][0]["invariant"]["phase"], "preservation")

    def test_typed(self):
        pred = {"typed": {"ensures": [{"le": [{"result": True}, {"arg": "limit"}]}]}}
        row = dict(id="x", description="Upper bound", **pred)
        report = obligations.collect(SCAN, dict(JSON, properties=[row]))
        rules, _ = compile_spec(obligations.to_spec(report), SCAN)
        self.assertIn("{root}", rules["p", "cap"][0]["proposition"])

    def test_frozen_hashes(self):
        doc = deepcopy(JSON)
        report = obligations.collect(SCAN, doc)
        record, = report["obligations"]
        args = dict(statement_sha256="b" * 64, root="Pkg.cap", assumptions=["A"],
                    dependencies={"helper": "1", "host": "2"})
        frozen = obligations.freeze(record, **args)
        for edit in (dict(statement_sha256="a" * 64), dict(root="Pkg.other"), dict(assumptions=["B"]),
                     dict(dependencies={"helper": "2", "host": "2"}),
                     dict(dependencies={"helper": "1", "host": "3"})):
            changed = obligations.freeze(record, **dict(args, **edit))
            self.assertNotEqual(frozen["sha256"], changed["sha256"])
        doc["properties"][0]["description"] += " revised"
        revised, = obligations.collect(SCAN, doc)["obligations"]
        self.assertNotEqual(frozen["sha256"], obligations.freeze(revised, **args)["sha256"])
        record["predicate"]["operation"] = "max"
        self.assertEqual(frozen["obligation"]["predicate"]["operation"], "min")
        with self.assertRaises(CheckError):
            obligations.to_spec(report)
        with self.assertRaises(CheckError):
            obligations.freeze(record, **args)
