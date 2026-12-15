"""Contract inventory coverage and audited finite-map conservation."""
from copy import deepcopy
import json
import os
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError, digest
from srbl_core.invariant_compiler import check_contract, compile_contract


ENDPOINTS = ["vault::deposit", "vault::withdraw"]
SUPPLY = dict(eq=[dict(storage="total_supply"), dict(sum=dict(collection="accounts", field="balance"))])
SPEC = dict(name="supply_conservation", kind="invariant", scope="contract", expression=SUPPLY,
            preserve=dict(endpoints="*", on_success=True, on_failure=True))
ACCOUNT = dict(collection="accounts", field="balance")
OWNER = dict(arg="owner")
POSITION = dict(field=dict(storage="position", field="principal"))
HAS_OWNER = dict(contains=dict(collection="accounts", key=OWNER))
ALL = {"forall": {"collection": "accounts", "as": "p",
                  "where": {"and": [{"ge": [{"row": {"var": "p", "field": "balance"}}, 0]},
                                    {"contains": {"collection": "accounts", "key": {"key": "p"}}}]}}}
STEPS = {"and": [
    {"implies": [{"outcome": "success"},
                 {"eq": [{"result": True}, {"sub": [{"new": "total"}, {"old": "total"}]}]}]},
    {"implies": [{"outcome": "failure"}, {"eq": [{"old": POSITION}, {"new": POSITION}]}]},
    {"implies": [HAS_OWNER, {"authorized": "owner"}]},
    {"eq": [{"lookup": dict(ACCOUNT, key=OWNER, default=0)}, {"external": "balance"}]},
    {"gt": [{"count": {"collection": "accounts"}}, 0]},
    {"ge": [{"ledger_time": True}, 0]},
    {"le": [{"at": {"collection": "prices", "index": {"arg": "index"}, "field": "price", "default": -1}},
            {"sum": {"collection": "prices", "field": "price", "kind": "vector"}}]},
    {"exists": {"collection": "prices", "kind": "vector", "as": "p",
                "where": {"gt": [{"row": {"var": "p", "field": "price"}}, 0]}}},
    ALL,
]}


class Contracts(unittest.TestCase):
    def test_supply(self):
        plan = compile_contract(SPEC, ENDPOINTS)
        self.assertEqual(plan, compile_contract(SPEC, list(reversed(ENDPOINTS))))
        example = Path(__file__).resolve().parents[2] / "examples/verification/supply-conservation.json"
        self.assertEqual(json.loads(example.read_text()), SPEC)
        self.assertEqual(plan["status"], "open")
        self.assertEqual(plan["scope"], "state")
        self.assertEqual(plan["projections"]["maps"], {"accounts": ["balance"]})
        self.assertEqual(plan["projections"]["scalars"], ["total_supply"])
        self.assertIn("SrblInvariant.conservation_history", plan["model_lemmas"])
        self.assertIn("SrblInvariant.history", plan["theorems"])
        self.assertIn("p.2.f_balance", plan["lean"])
        self.assertIn("validProjection", plan["lean"])
        self.assertTrue(all(o["status"] == "open" for o in plan["obligations"]))
        for endpoint in ENDPOINTS:
            self.assertEqual({o["kind"] for o in plan["obligations"] if o.get("endpoint") == endpoint},
                             {"simulation", "success", "failure", "rollback", "frame", "reachability"})
        more = compile_contract(SPEC, [*ENDPOINTS, "vault::other"])
        self.assertNotEqual(more["lean"], plan["lean"])

    def test_bindings_never_discharge_simulation(self):
        stub = dict(endpoints={ENDPOINTS[0]: dict(status="checked_under_model", operations=[{"op": "set"}])})
        plan = compile_contract(SPEC, ENDPOINTS, bindings=stub)
        simulations = [o for o in plan["obligations"] if o["kind"] == "simulation"]
        self.assertEqual(simulations[0]["storage_binding"], "checked_under_model")
        self.assertEqual(simulations[1]["storage_binding"], "open")
        self.assertTrue(all(o["status"] == "open" for o in simulations))
        self.assertEqual(plan["source_correspondence"], "open")

    def test_transition(self):
        plan = compile_contract(dict(SPEC, expression=STEPS), ENDPOINTS)
        self.assertEqual(plan["scope"], "transition")
        self.assertEqual(plan["model_lemmas"], [])
        self.assertIn("s.slot_total", plan["lean"])
        self.assertIn("t.slot_total", plan["lean"])
        self.assertIn("onFailure", plan["lean"])
        self.assertEqual(plan["projections"]["vectors"], {"prices": ["price"]})
        self.assertEqual(plan["projections"]["records"], {"position": ["principal"]})
        self.assertEqual(plan["projections"]["authorization"], ["owner"])

    def test_coverage_cannot_drop_obligations(self):
        for endpoints in ([], [ENDPOINTS[0]] * 2, [" "]):
            with self.assertRaises(CheckError):
                compile_contract(SPEC, endpoints)
        for override in (dict(endpoints=ENDPOINTS[:1]), dict(endpoints=ENDPOINTS + ["extra"]),
                         dict(on_success=False), dict(on_failure=1)):
            with self.assertRaises(CheckError):
                compile_contract(dict(SPEC, preserve=dict(SPEC["preserve"], **override)), ENDPOINTS)
        compile_contract(dict(SPEC, preserve=dict(SPEC["preserve"], endpoints=ENDPOINTS)), ENDPOINTS)

    def test_bad_types_and_unbound_variables_rejected(self):
        for expr in ({"eq": [1, 1]}, {"eq": [{"key": "none"}, 0]},
                     {"eq": [{"storage": "x\naxiom y : False"}, 0]}, {"eq": [POSITION, False]},
                     {"eq": [{"result": True}, 0]}, {"eq": [{"storage": "accounts"}, SUPPLY["eq"][1]]},
                     {"eq": [{"lookup": dict(ACCOUNT, key=OWNER)}, 0]}, {"unknown": "amount"},
                     {"sum": ACCOUNT}, {"and": [ALL, {"eq": [{"storage": "accounts"}, 1]}]}):
            with self.subTest(expr=expr), self.assertRaises(CheckError):
                compile_contract(dict(SPEC, expression=expr), ENDPOINTS)

    def test_changed_field_changes_statement_source(self):
        edited = deepcopy(SPEC)
        edited["expression"]["eq"][1]["sum"]["field"] = "shares"
        first, second = (compile_contract(doc, ENDPOINTS) for doc in (SPEC, edited))
        self.assertNotEqual(first["spec_sha256"], second["spec_sha256"])
        self.assertNotEqual(first["lean"], second["lean"])

    @unittest.skipUnless(os.environ.get("SRBL_E2E") == "1", "requires primed Lean project")
    def test_replay(self):
        with tempfile.TemporaryDirectory() as work:
            for i, expr in enumerate([SUPPLY, STEPS, {"ge": [{"ledger_time": True}, 0]},
                                      {"ge": [{"count": {"collection": "a"}}, 0]}]):
                out = Path(work) / str(i)
                report = check_contract(dict(SPEC, expression=expr), ENDPOINTS, out, Path(__file__).resolve().parents[2])
                self.assertEqual(report["status"], "open")
                self.assertEqual(report["model_status"], "checked_under_assumptions")
                self.assertEqual(report["proof_sha256"], digest(out / "Invariant.lean"))
                self.assertEqual(set(report["statements"]), set(report["theorems"]))
                self.assertEqual(report["model_replay"]["status"], "passed")
                self.assertEqual(set(report["dependencies"]), set(report["theorems"]))
                self.assertEqual(set(report["theorem_assurance"]), set(report["theorems"]))
                self.assertTrue(all(entry["level"] == "L2" for entry in report["theorem_assurance"].values()))
                if expr == SUPPLY:
                    for op in ("set", "remove"):
                        uses = report["dependencies"][f"SrblInvariant.sdk_{op}_conservation"]
                        self.assertIn(f"SorobanLean.SDK.Map.sumBy_{op}", uses["imports"])


if __name__ == "__main__":
    unittest.main()
