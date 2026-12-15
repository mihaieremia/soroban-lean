"""Portable controls for the typed invariant path inventory."""
from copy import deepcopy
import unittest

from srbl_core.execution import CheckError
from srbl_core.invariant_paths import compile_paths


INVENTORY = ["vault::deposit", "vault::retry"]
SCAN = {"packages": {"vault": {"endpoints": [
    {"name": "deposit", "abi": {"inputs": [{"name": "amount", "type": "i128"}], "outputs": []}},
    {"name": "retry", "abi": {"inputs": [], "outputs": ["bool"]}},
]}}}
BINDINGS = {"endpoints": {"vault::deposit": {"operations": [
    {"op": "set", "durability": "persistent"}, {"op": "set", "durability": "persistent"}],
    "dependency_graph": {"status": "resolved"}}}}


class PathInventory(unittest.TestCase):
    def test_duplicates_missing_and_invented_endpoints(self):
        for inventory in [[], [" "], INVENTORY[:1], INVENTORY * 2, INVENTORY + ["vault::other"]]:
            with self.subTest(inventory=inventory), self.assertRaises(CheckError):
                compile_paths(inventory, state_only=True, scan=SCAN)
        with self.assertRaises(CheckError):
            compile_paths(INVENTORY, state_only=True, bindings={"endpoints": {"bad": {}}})

    def test_unknown_bindings_and_unsafe_names(self):
        target = "vault::a\naxiom forged : False"
        plan = compile_paths([target], state_only=True)
        self.assertNotIn(target, plan["lean"])
        self.assertIn("structure PathBindings", plan["lean"])
        self.assertIn("theorem history_of_paths", plan["lean"])
        self.assertIn("FailureCover", plan["lean"])
        self.assertNotIn("relationOnFailure", plan["lean"])
        self.assertTrue({"other", "unresolved_inputs", "unresolved_storage", "budget", "trap", "cross_contract"}
                        <= {o["site"] for o in plan["obligations"] if o["kind"] == "path_failure"})

    def test_repeated_operation_paths_and_semantic_pins(self):
        def generate(bindings=BINDINGS, scan=SCAN, inventory=INVENTORY):
            return compile_paths(inventory, state_only=False, bindings=bindings, scan=scan)
        plan = generate()
        self.assertEqual(plan, generate(inventory=INVENTORY[::-1]))
        self.assertIn("relationOnFailure", plan["lean"])
        rows = [o for o in plan["obligations"] if o["kind"] == "path_failure" and
                o["endpoint"] == "vault::deposit"]
        self.assertEqual([o["site"] for o in rows if "operation_index" in o], ["storage_0", "storage_1"])
        self.assertIn("at_storage_1 : FailurePath", plan["lean"])
        self.assertTrue(all(o["status"] == "open" and o["requires_relation_on_failure"] for o in rows))
        changed = deepcopy(BINDINGS)
        changed["endpoints"]["vault::deposit"]["operations"][1]["durability"] = "temporary"
        self.assertNotEqual(plan["lean"], generate(bindings=changed)["lean"])
        scan = deepcopy(SCAN)
        scan["packages"]["vault"]["endpoints"][0]["abi"]["inputs"][0]["type"] = "u128"
        self.assertNotEqual(plan["lean"], generate(scan=scan)["lean"])


if __name__ == "__main__":
    unittest.main()
