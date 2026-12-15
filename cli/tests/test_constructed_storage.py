"""Use ConstructedStorage.rs compiler output from check_projections.py."""
import copy
import os
from pathlib import Path
import unittest

from srbl_core import transition_report as tr
from srbl_core.execution import CheckError
from srbl_core.storage_transition import UnsupportedTransition
from srbl_core import type_compiler


@unittest.skipUnless(os.getenv("SRBL_CONSTRUCTED_RUN"), "requires ConstructedStorage.rs capture")
class ConstructedStorage(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = Path(os.environ["SRBL_CONSTRUCTED_RUN"]).resolve()
        cls.doc = tr.read(root / "capture/contract.llbc")
        cls.schema = type_compiler.extract(root / "wasm/strict_registry.wasm", crate=root)
        src = root / "src/lib.rs"
        cls.sources = {line.split("pub fn ")[1].split("(")[0]: dict(
            file="src/lib.rs", source_sha256=tr.digest(src), line=n, end_line=n + (2 if "fn position(" in line else 3), status="resolved")
            for n, line in enumerate(src.read_text().splitlines(), 1) if "pub fn " in line}
        cls.models = {n: tr.project(cls.doc, src, n) for n, src in cls.sources.items()}
        cls.spec = tr.read(Path(__file__).resolve().parents[2] / "experiments/strict/KeyedStorage.json")

    def bind(self, spec):
        subject = tr._subject(self.schema, self.models["position"], self.models)
        keys = sorted("strict-registry::" + n for n in self.sources)
        row = dict(source="invariant", predicate=spec, sha256=tr.fingerprint(spec), entrypoints=keys)
        metadata = tr.keyed_policy.bind(subject, dict(repository=dict(inventory=keys), obligations=[row]))
        return subject, metadata, tr.plan(subject)

    def test_widening_and_policy(self):
        deposit = self.models["deposit"]
        self.assertEqual(deposit["slots"], [1])
        self.assertEqual(deposit["record_fields"], [
            dict(name="balance", source="u64", index=2, type="i128"),
            dict(name="updated_at", source="u32", index=0, type="u64")])
        subject, metadata, plan = self.bind(self.spec)
        self.assertTrue(all(w["status"] == "open" for w in metadata["writers"]))
        with self.assertRaisesRegex(CheckError, "missing constructed input proof"):
            tr.keyed_policy.replayed(metadata, subject, {})
        self.assertIn("RecordProof.Ledger.History.policy_local_history", plan["theorems"])
        evidence = tr.keyed_policy.replayed(metadata, subject, plan["theorems"])
        self.assertIn("initial", evidence["premises"])
        self.assertIn("snapshot_changes", evidence["premises"])
        self.assertFalse(evidence["snapshots"]["concrete_receipts_checked"])
        self.assertEqual(len(evidence["snapshots"]["theorems"]), 3)
        for claim in evidence["snapshots"]["theorems"]:
            with self.assertRaisesRegex(CheckError, "missing snapshot proof"):
                tr.keyed_policy.replayed(metadata, subject, set(plan["theorems"]) - {claim})
        self.assertNotIn("same_contract_calls", evidence["premises"])
        self.assertNotIn("(same : ∀", plan["source"].split("theorem policy_history ")[1])
        with self.assertRaisesRegex(CheckError, "missing same-contract proof"):
            tr.keyed_policy.replayed(metadata, subject, set(plan["theorems"]) - {evidence["same_contract_theorem"]})
        self.assertEqual(len(evidence["initialization"]["theorems"]), 2)
        for claim in evidence["initialization"]["theorems"]:
            with self.assertRaisesRegex(CheckError, "missing initialization proof"):
                tr.keyed_policy.replayed(metadata, subject, set(plan["theorems"]) - {claim})
        self.assertNotIn("(write : ∀", plan["source"].split("theorem policy_history ")[1])

    def test_stricter_policy_retains_input_obligation(self):
        spec = copy.deepcopy(self.spec)
        spec["expression"]["and"][1]["le"][1] -= 1
        subject, metadata, plan = self.bind(spec)
        evidence = tr.keyed_policy.replayed(metadata, subject, plan["theorems"])
        self.assertNotIn("initialization", evidence)
        self.assertNotIn("snapshots", evidence)
        self.assertIn("same_contract_calls", evidence["premises"])
        self.assertNotIn("same_contract_theorem", evidence)
        self.assertIn("(same : ∀", plan["source"].split("theorem policy_history ")[1])
        self.assertNotIn("RecordProof.Ledger.History.policy_input_0", plan["theorems"])
        self.assertIn("RecordProof.Ledger.History.policy_input_1", plan["theorems"])
        self.assertNotIn("RecordProof.Ledger.History.policy_local_history", plan["theorems"])
        self.assertIn("(write : ∀", plan["source"].split("theorem policy_history ")[1])

    def test_arithmetic_limits(self):
        spec = tr.read(Path(__file__).resolve().parents[2] / "experiments/strict/RecordArithmetic.json")
        _, _, plan = self.bind(spec)
        automatic = "RecordProof.Ledger.History.policy_all_edits"
        self.assertIn(automatic, plan["theorems"])
        for index, op, delta in [(2, "le", -1), (3, "ge", 1), (4, "le", -1), (5, "ge", 1)]:
            stricter = copy.deepcopy(spec)
            stricter["expression"]["and"][index][op][1] += delta
            _, _, plan = self.bind(stricter)
            self.assertNotIn(automatic, plan["theorems"])
            self.assertNotIn("RecordProof.Ledger.History.policy_input_0", plan["theorems"])
            self.assertIn("RecordProof.Ledger.History.policy_input_1", plan["theorems"])

    def test_reject_changed_destination(self):
        doc = copy.deepcopy(self.doc)
        fn = doc["translated"]["fun_decls"][self.models["deposit"]["declaration"]]
        stmts = fn["body"]["Structured"]["body"]["statements"]
        cast = next(s["kind"]["Assign"][1]["UnaryOp"][0]["Cast"] for s in stmts
                    if "Assign" in s["kind"] and "UnaryOp" in s["kind"]["Assign"][1])
        cast["Scalar"]["Integer"] = {"Unsigned": "U32"}
        with self.assertRaisesRegex(UnsupportedTransition, "lossless widening"):
            tr.project(doc, self.sources["deposit"], "deposit")


if __name__ == "__main__":
    unittest.main()
