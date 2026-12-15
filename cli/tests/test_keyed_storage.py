"""Use the offline KeyedStorage.rs capture from experiments/strict/check_projections.py."""
import copy
import os
from pathlib import Path
import unittest

from srbl_core import transition_report as tr, type_compiler
from srbl_core.storage_transition import UnsupportedTransition


@unittest.skipUnless(os.getenv("SRBL_KEYED_RUN"), "requires KeyedStorage.rs capture")
class KeyedStorage(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        root = Path(os.environ["SRBL_KEYED_RUN"]).resolve()
        cls.wasm = root / "wasm/strict_registry.wasm"
        cls.doc = tr.read(root / "capture/contract.llbc")
        cls.schema = type_compiler.extract(root / "wasm/strict_registry.wasm", crate=root)
        src = root / "src/lib.rs"
        cls.sources = {line.split("pub fn ")[1].split("(")[0]: dict(
            file="src/lib.rs", source_sha256=tr.digest(src), line=n, end_line=n + 2, status="resolved")
            for n, line in enumerate(src.read_text().splitlines(), 1) if "pub fn " in line}

    def test_record_write(self):
        model = tr.project(self.doc, self.sources["save"], "save")
        self.assertEqual(model["inputs"], ["Address", "Position"])
        self.assertEqual(model["slots"], [0])
        self.assertEqual(model["value_slot"], 1)
        self.assertIn(".v_Position a0", model["source"])
        self.assertIn(".set a1", model["source"])
        schema = copy.deepcopy(self.schema)
        fn = next(f for f in schema["functions"] if f["name"] == "save")
        fn["inputs"].reverse()
        with self.assertRaisesRegex(UnsupportedTransition, "different storage operation ABI"):
            tr.plan(dict(schema=schema, transition=model))

    def test_direct_record_numeric_bounds_keep_removal_open(self):
        models = {n: tr.project(self.doc, src, n) for n, src in self.sources.items()}
        subject = tr._subject(self.schema, models["position"], models)
        spec = tr.read(Path(__file__).resolve().parents[2] / "experiments/strict/KeyedStorage.json")
        subject["record_policy"] = spec
        expr = spec["expression"]["and"]
        expr[0]["ge"][1] = -(2**127)
        expr[1]["le"][1] = 2**64 - 1
        x, y = expr[0]["ge"][0], expr[1]["le"][0]
        product = {"mul": [{"mul": [x, y]}, y]}
        expr.extend([{"ge": [product, -(2**127)*(2**64-1)**2]},
                     {"le": [product, (2**127-1)*(2**64-1)**2]}])
        plan = tr.plan(subject)
        self.assertIn("import SorobanLean.SDK.RecordBounds", plan["source"])
        self.assertIn("SorobanLean.SDK.RecordBounds.product", plan["source"])
        for i in [1, 2]:
            self.assertIn(f"RecordProof.Ledger.History.policy_input_{i}", plan["theorems"])
        self.assertNotIn("RecordProof.Ledger.History.policy_input_0", plan["theorems"])
        self.assertNotIn("RecordProof.Ledger.History.policy_all_edits", plan["theorems"])
        expr[0]["ge"][1] += 1
        self.assertNotIn("RecordProof.Ledger.History.policy_input_1", tr.plan(subject)["theorems"])

    def test_history_binding(self):
        models = {n: tr.project(self.doc, src, n) for n, src in self.sources.items()}
        subject = tr._subject(self.schema, models["position"], models)
        writers = subject["writers"]
        self.assertEqual([w["endpoint"].split("::")[-1] for w in writers], ["erase", "replace", "save"])
        self.assertEqual([w.get("value_slot") for w in writers], [None, 0, 1])
        proof = tr.plan(subject)
        for claim in ("binding", "read_history", "return_history", "disjoint", "preserves", "adaptive_calls", "foreign_edits",
                        "dispatch_roundtrip", "dispatch_exact", "dispatch_rejected", "dispatch_bound", "dispatch_frame", "dispatch_history",
                        "installed_identity", "installed_rejected", "installed_bound", "installed_frame",
                        "installed_no_effect", "installed_separation", "installed_history"):
            self.assertIn("RecordProof.Ledger.History." + claim, proof["theorems"])
        self.assertIn("Writer1.target ctx a0 a1).key, some a0", proof["source"])
        self.assertIn("Writer2.target ctx a0 a1).key, some a1", proof["source"])
        with self.assertRaisesRegex(UnsupportedTransition, "duplicate writer method"):
            tr.plan(dict(subject, writers=writers + [writers[0]]))
        for change in (dict(durability="temporary"), dict(key=("strict_registry::DataKey", "Pair")),
                       dict(value_type="u32")):
            with self.subTest(change=change):
                wrong = dict(writers[-1], **change)
                self.assertNotIn("writers", tr._subject(self.schema, models["position"], {"wrong": wrong}))
                with self.assertRaisesRegex(UnsupportedTransition, "incompatible keyed history"):
                    tr.plan(dict(subject, writers=[wrong]))

    def test_dispatch_artifact(self):
        from srbl_core.execution import CheckError
        package = dict(wasm=tr.digest(self.wasm), schema=tr.fingerprint(self.schema))
        self.assertEqual(tr._writer_artifact(self.schema, package, self.wasm), package["wasm"])
        models = {n: tr.project(self.doc, src, n) for n, src in self.sources.items()}
        subject = tr._subject(self.schema, models["position"], models)
        self.assertIn("def artifactHash : ContractTtl.Hash := 0x" + package["wasm"], tr.plan(subject)["source"])
        wrong = dict(self.schema, wasm_sha256="0" * 64)
        with self.assertRaisesRegex(CheckError, "different writer dispatch artifact"):
            tr._writer_artifact(wrong, dict(package, schema=tr.fingerprint(wrong)), self.wasm)
        for malformed in (None, "0" * 63, "g" * 64):
            with self.assertRaisesRegex(UnsupportedTransition, "invalid writer Wasm digest"):
                tr.plan(dict(subject, schema=dict(self.schema, wasm_sha256=malformed)))

    def test_locked_policy(self):
        from srbl_core.execution import CheckError
        models = {n: tr.project(self.doc, src, n) for n, src in self.sources.items()}
        inventory = sorted("strict-registry::" + n for n in self.sources)
        fixture = Path(__file__).resolve().parents[2] / "experiments/strict/KeyedStorage.json"
        spec = tr.read(fixture)
        row = dict(source="invariant", predicate=spec, sha256=tr.fingerprint(spec), entrypoints=inventory)
        report = dict(repository=dict(inventory=inventory), obligations=[row])
        subject = tr._subject(self.schema, models["position"], models)
        metadata = tr.keyed_policy.bind(subject, report)
        self.assertEqual(metadata["status"], "open")
        self.assertEqual(metadata["writers"][0]["premise"], "exclude_matching_removal")
        plan = tr.plan(subject)
        self.assertIn("f_balance := v.f_balance.toInt", plan["source"])
        self.assertIn("f_updated_at := Int.ofNat v.f_updated_at.toNat", plan["source"])
        self.assertIn("RecordProof.Ledger.History.policy_history", plan["theorems"])
        self.assertIn("RecordPolicy.project w0", plan["source"])
        self.assertIn("RecordPolicy.project w1", plan["source"])
        row["predicate"] = copy.deepcopy(spec)
        row["predicate"]["expression"]["and"][0]["ge"][1] = 50
        with self.assertRaisesRegex(CheckError, "changed record predicate"):
            tr.keyed_policy.bind(subject, report)
        for field in (dict(storage="position", field="unknown"), dict(storage="other", field="balance")):
            row["predicate"]["expression"] = {"ge": [{"field": field}, 0]}
            row["sha256"] = tr.fingerprint(row["predicate"])
            fresh = tr._subject(self.schema, models["position"], models)
            self.assertIn("diagnostic", tr.keyed_policy.bind(fresh, report))
            self.assertNotIn("record_policy", fresh)

    def test_field_order(self):
        model = tr.project(self.doc, self.sources["exists"], "exists")
        self.assertEqual(model["slots"], [1, 0])
        self.assertIn(".v_Pair a1 a0", model["source"])
        doc = copy.deepcopy(self.doc)
        fn = doc["translated"]["fun_decls"][model["declaration"]]
        ops = fn["body"]["Structured"]["body"]["statements"]
        fields = next(op["kind"]["Assign"][1]["Aggregate"][1] for op in ops
                      if "Assign" in op["kind"] and "Aggregate" in op["kind"]["Assign"][1])
        fields.reverse()
        with self.assertRaisesRegex(UnsupportedTransition, "different key field"):
            tr.project(doc, self.sources["exists"], "exists")


if __name__ == "__main__":
    unittest.main()
