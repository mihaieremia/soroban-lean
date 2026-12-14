"""Path accounting through the strict invariant compiler and independent replay."""
from copy import deepcopy
import json
import os
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import correspondence, invariant_compiler
from srbl_core.execution import CheckError


ROOT = Path(__file__).resolve().parents[1]
INVENTORY = ["vault::put", "vault::read"]
SPEC = dict(name="nonnegative_total", kind="invariant", scope="contract",
            expression={"ge": [{"storage": "total"}, 0]},
            preserve=dict(endpoints="*", on_success=True, on_failure=True))
SCAN = {"packages": {"vault": {"wasm": {"sha256": "0" * 64}, "endpoints": [
    {"name": "put", "abi": {"inputs": [{"name": "x", "type": "u32"}], "outputs": []}},
    {"name": "read", "abi": {"inputs": [], "outputs": ["u32"]}},
]}}}
BINDINGS = {"endpoints": {"vault::put": {"status": "checked_under_model",
             "operations": [{"op": "set", "durability": "persistent"}]}}}


class PathReplay(unittest.TestCase):
    def test_inventory_and_obligations_remain_open(self):
        for transition in [False, True]:
            spec = dict(SPEC, expression={"eq": [{"old": "total"}, {"new": "total"}]}) if transition else SPEC
            plan = invariant_compiler.compile_contract(spec, INVENTORY, scan=SCAN, bindings=BINDINGS)
            self.assertEqual(plan["scope"], "transition" if transition else "state")
            self.assertEqual(plan["status"], "open")
            self.assertEqual(plan["source_correspondence"], "open")
            self.assertEqual(len(plan["theorems"]), len(set(plan["theorems"])))
            for endpoint in INVENTORY:
                rows = [o for o in plan["obligations"] if o.get("endpoint") == endpoint]
                kinds = {o["kind"] for o in rows}
                self.assertTrue({"simulation", "success", "failure", "rollback", "frame", "reachability",
                                 "path_success", "path_failure", "path_coverage"} <= kinds)
                self.assertTrue(all(o["status"] == "open" for o in rows))
                failures = [o for o in rows if o["kind"] == "path_failure"]
                sites = [o["site"] for o in failures]
                self.assertEqual(len(sites), len(set(sites)))
                self.assertTrue({"other", "budget", "trap"} <= set(sites))
                if endpoint == "vault::put":
                    self.assertTrue({"input_0", "storage_0"} <= set(sites))
                for failure in failures:
                    self.assertEqual(failure["requires_relation_on_failure"], transition)
                    theorem = failure["conditional_theorem"]
                    self.assertIn(theorem, plan["theorems"])
                    self.assertIn("#audit_local_soroban_theorem " + theorem + "\n", plan["lean"])

    def test_same_arity_changes_remain_visible(self):
        def index(scan, bindings):
            plan = invariant_compiler.compile_contract(SPEC, INVENTORY, scan=scan, bindings=bindings)
            return {(o["endpoint"], o["site"]): o for o in plan["obligations"] if o["kind"] == "path_failure"}

        prior = index(SCAN, BINDINGS)
        scan, bindings = deepcopy(SCAN), deepcopy(BINDINGS)
        scan["packages"]["vault"]["endpoints"][0]["abi"]["inputs"][0]["type"] = "i32"
        bindings["endpoints"]["vault::put"]["operations"][0]["durability"] = "temporary"
        edited = index(scan, bindings)
        self.assertEqual(set(prior), set(edited))
        for site, pin in (("input_0", "input_sha256"), ("storage_0", "operation_sha256")):
            key = ("vault::put", site)
            self.assertNotEqual(prior[key][pin], edited[key][pin])
        self.assertEqual(prior[("vault::read", "other")], edited[("vault::read", "other")])

    def test_replay_rejects_dropped_path_even_if_lean_is_unchanged(self):
        first = invariant_compiler.compile_contract(SPEC, INVENTORY, scan=SCAN, bindings=BINDINGS)
        second = deepcopy(first)
        row = next(o for o in second["obligations"]
                   if o["kind"] == "path_failure" and o["site"] == "storage_0")
        second["obligations"].remove(row)
        # Isolate the metadata comparison before the second Lean pass.
        with tempfile.TemporaryDirectory() as work, \
                patch.object(invariant_compiler, "compile_contract", side_effect=[first, second]), \
                patch.object(invariant_compiler, "run"), \
                patch.object(invariant_compiler, "statement_hashes", return_value={}):
            with self.assertRaisesRegex(CheckError, "changed during regeneration"):
                invariant_compiler.check_contract(SPEC, INVENTORY, Path(work) / "proof", ROOT,
                                                  scan=SCAN, bindings=BINDINGS)

    @unittest.skipUnless(os.environ.get("SRBL_E2E") == "1", "requires primed Lean project")
    def test_strict_row_replays_without_promoting_path_claims(self):
        # Use the same synthetic ABI and bindings as the metadata tests. Both Lean passes are real.
        with tempfile.TemporaryDirectory() as work, patch("srbl_core.storage_binding.bind", return_value=BINDINGS):
            folder = Path(work) / "stateful" / "0"
            row, exit_code = correspondence.contract_invariant(SPEC, SCAN, ROOT, folder)
            self.assertEqual(exit_code, 3)
            self.assertEqual(row["proof"], "open")
            report = json.loads((Path(work) / row["model_report"]).read_text())
            self.assertEqual(row["model_evidence"]["obligations"], report["obligations"])
            self.assertEqual(row["model_evidence"]["statements"], report["statements"])
            self.assertEqual(report["model_replay"]["status"], "passed")
            changed = deepcopy(SCAN)
            changed["packages"]["vault"]["endpoints"][0]["abi"]["inputs"][0]["type"] = "i32"
            updated = invariant_compiler.check_contract(SPEC, INVENTORY, Path(work) / "edited", ROOT,
                                                        scan=changed, bindings=BINDINGS)
            self.assertNotEqual(report["path_inventory_sha256"], updated["path_inventory_sha256"])
            self.assertNotEqual(report["model_subject_sha256"], updated["model_subject_sha256"])
            from srbl_core.execution import digest
            base = Path(work)
            receipt = dict(repository=dict(inventory=INVENTORY), artifacts={
                str(p.relative_to(base)): digest(p) for p in (folder / "proof").rglob("*") if p.is_file()})
            correspondence._inspect_invariant(base, receipt, row)
            changed = deepcopy(row)
            changed["model_evidence"]["obligations"].pop()
            with self.assertRaisesRegex(CheckError, "different invariant obligation"):
                correspondence._inspect_invariant(base, receipt, changed)
            paths = [o for o in report["obligations"] if o["kind"].startswith("path_")]
            self.assertEqual({o["endpoint"] for o in paths}, set(INVENTORY))
            for path in paths:
                name = path["conditional_theorem"]
                self.assertEqual(path["status"], "open")
                self.assertIn(name, report["dependencies"])
                self.assertIn(name, report["statements"])
                assurance = report["theorem_assurance"][name]
                self.assertEqual(assurance["level"], "L2")
                self.assertNotEqual(assurance["sha256"], updated["theorem_assurance"][name]["sha256"])
                for field in ("host_correspondence", "sdk_correspondence", "source_correspondence"):
                    self.assertEqual(assurance[field], "open")


if __name__ == "__main__":
    unittest.main()
