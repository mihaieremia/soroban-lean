"""Supply composition checks against the local, generated strict fixture."""
from copy import deepcopy
import os
from pathlib import Path
import tempfile
import unittest

from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError
from srbl_core.invariant_compiler import check_contract, compile_contract
from srbl_core.pipeline import read
from srbl_core.storage_binding import bind
from srbl_core.supply_binding import _slot

ROOT = Path(__file__).resolve().parents[1]
SPEC = read(ROOT / "experiments/strict/invariants.json")
ENDPOINTS = ["strict-registry::initialize", "strict-registry::read"]


class ProjectionNames(unittest.TestCase):
    def test_exact_or_unambiguous_snake_case(self):
        for name in ("TotalSupply", "total_supply"):
            _slot(name, "TotalSupply", ["Accounts", "TotalSupply"])
        for name, keys in [("total_supply", ["total_supply", "TotalSupply"]),
                           ("total", ["TotalSupply"]), ("total_supply", ["Accounts"])]:
            with self.assertRaises(CheckError):
                _slot(name, "TotalSupply", keys)

    def test_missing_inventory_or_bindings(self):
        for scan, endpoints in [({"packages": {}}, ENDPOINTS), ({"packages": {"a": {}}}, ENDPOINTS),
                                ({"packages": {"a": {}}}, [*ENDPOINTS, "strict-registry::other"])]:
            plan = compile_contract(SPEC, endpoints, scan=scan)
            self.assertEqual(plan["storage_composition"]["status"], "open")
            self.assertTrue(plan["storage_composition"]["diagnostics"])
            self.assertNotIn("SupplyBinding.history", plan["theorems"])


@unittest.skipUnless(os.environ.get("SRBL_STRICT_SCAN"), "set SRBL_STRICT_SCAN to the local fixture scan report")
class Composition(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.work = tempfile.TemporaryDirectory()
        cls.addClassCleanup(cls.work.cleanup)
        cls.scan = read(Path(os.environ["SRBL_STRICT_SCAN"]))
        cls.bindings = bind(cls.scan, ROOT, Path(cls.work.name) / "bindings")

    def test_replay(self):
        report = check_contract(SPEC, ENDPOINTS, Path(self.work.name) / "proof", ROOT,
                                bindings=self.bindings, scan=self.scan)
        bridge = report["storage_composition"]
        self.assertEqual(bridge["status"], "checked_under_model")
        self.assertEqual(bridge["replay"], "passed")
        self.assertEqual(bridge["initializer"], ENDPOINTS[0])
        self.assertEqual(bridge["reader"], ENDPOINTS[1])
        self.assertEqual(report["status"], "open")
        self.assertTrue(all(o["status"] == "open" for o in report["obligations"]))
        edges = report["dependencies"]
        self.assertIn("ResetProof.RecordBinding.effect", edges["SupplyBinding.initialization"]["edges"])
        self.assertIn("LookupProof.RecordBinding.lookup", edges["SupplyBinding.read_unchanged"]["edges"])
        self.assertIn("SupplyBinding.initialization", edges["SupplyBinding.writable_initialize"]["edges"])
        self.assertIn("SupplyBinding.history", edges["SupplyBinding.initialized_history"]["edges"])

    def test_mismatch_keeps_generic_proof_only(self):
        for case in ("supply", "field", "tampered", "missing", "extra"):
            spec, rows = deepcopy(SPEC), deepcopy(self.bindings)
            endpoints = ENDPOINTS.copy()
            if case == "supply":
                spec["expression"]["eq"][0]["storage"] = "different_total"
            elif case == "field":
                spec["expression"]["eq"][1]["sum"]["field"] = "owner"
            elif case == "tampered":
                rows["endpoints"][ENDPOINTS[1]]["proof_sha256"] = "0" * 64
            elif case == "missing":
                del rows["endpoints"][ENDPOINTS[0]]
            else:
                endpoints.append("strict-registry::another")
            rows["sha256"] = fingerprint({k: v for k, v in rows.items() if k != "sha256"})
            plan = compile_contract(spec, endpoints, bindings=rows, scan=self.scan)
            with self.subTest(case=case):
                self.assertEqual(plan["storage_composition"]["status"], "open")
                self.assertTrue(plan["storage_composition"]["diagnostics"])
                self.assertIn("SrblInvariant.history", plan["theorems"])
                self.assertNotIn("SupplyBinding.history", plan["theorems"])


if __name__ == "__main__":
    unittest.main()
