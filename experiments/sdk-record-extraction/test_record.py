"""Structural and independent evidence checks. Pass the paired output directory."""
import json
from pathlib import Path
import sys
import unittest

from lower import expand, USES
from replay import HERE, ROOT, adapters, digest, hashes, mir_digest, sources, statements


class RecordTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.pins = json.loads((HERE / "pins.json").read_bytes())

    def raw(self):
        return json.loads((out / "initial/contract.llbc").read_bytes())

    def test_exact_inputs(self):
        self.assertEqual(sources(), self.pins["sources"])
        doc = self.raw()
        self.assertEqual(mir_digest(doc), self.pins["mir"])
        lowered, trace = expand(doc)
        self.assertEqual(mir_digest(doc), self.pins["mir"])
        self.assertEqual(mir_digest(lowered), self.pins["lowered"])
        self.assertEqual(trace, USES)
        for k, v in doc["translated"].items():
            if k != "fun_decls":
                self.assertEqual(v, lowered["translated"][k])
        before, after = [x["translated"]["fun_decls"] for x in (doc, lowered)]
        self.assertEqual(len(before), len(after))
        self.assertEqual({i for i in range(len(before)) if before[i] != after[i]}, {u[0] for u in USES})

    def test_wrong_literal(self):
        doc = self.raw()
        doc["translated"]["global_decls"][79]["value"]["Untagged"][0]["Str"] = "rewards"
        with self.assertRaisesRegex(ValueError, "literals"):
            expand(doc)

    def test_mutable_reference(self):
        doc = self.raw()
        body = doc["translated"]["fun_decls"][328]["body"]["Structured"]["body"]
        body["statements"][2]["kind"]["Assign"][1]["Ref"]["kind"] = "Mut"
        with self.assertRaisesRegex(ValueError, "mutable"):
            expand(doc)

    def test_other_call(self):
        doc = self.raw()
        ops = doc["translated"]["fun_decls"][355]["body"]["Structured"]["body"]["statements"]
        ops[-4]["kind"]["Call"]["call"]["func"]["Regular"]["kind"]["Fun"] = 27
        with self.assertRaisesRegex(ValueError, "unexpected call"):
            expand(doc)

    def test_anon_inlining(self):
        doc = self.raw()
        doc["translated"]["options"]["inline_anon_consts"] = True
        with self.assertRaisesRegex(ValueError, "blanket"):
            expand(doc)

    def test_adapter_bodies_required(self):
        doc = self.raw()
        rows = adapters(doc)
        self.assertEqual(len(rows), 28)
        for row in rows:
            with self.subTest(method=row["method"], line=row["line"]):
                fn = doc["translated"]["fun_decls"][row["declaration"]]
                body, fn["body"] = fn["body"], "Opaque"
                with self.assertRaisesRegex(ValueError, "missing or changed adapter"):
                    adapters(doc)
                fn["body"] = body

    def test_no_option_dispatch_callbacks(self):
        names = json.loads((out / "initial/callbacks.json").read_bytes())
        self.assertEqual(len(names), 279)
        self.assertEqual(len(set(names.values())), len(names))
        for method in (".branch", ".from_residual", ".try_into_val", ".into_val_for_contract_fn",
                       ".try_from_val_for_contract_fn", ".from_val", ".into_val"):
            self.assertFalse(any(k.endswith(method) for k in names), method)
        self.assertFalse(any("TryFromValEOption" in k for k in names))
        for method in ("soroban_sdk.map.Map.get", "soroban_sdk.map.Map.try_get",
                       "soroban_sdk.storage.Persistent.get", "soroban_sdk.storage.Persistent.set",
                       "soroban_sdk.storage.Storage.get", "soroban_sdk.storage.Storage.set",
                       "soroban_sdk.storage.Storage.persistent"):
            self.assertNotIn(method, names)
        for callback in ("mapGetRaw", "mapHas", "getData", "hasData", "putData", "unwrapResult"):
            self.assertIn("Calls." + callback, names.values())
        self.assertIn("Calls.fromVoid", names.values())

    def test_ledger(self):
        report = json.loads((out / "report.json").read_bytes())
        self.assertEqual(report["ledger_projection"], "conditional")
        self.assertEqual(set(self.pins["state_statements"]),
                         {"RecordProof.Ledger.distinct", "RecordProof.Ledger.initialize_refines"})
        deps = self.pins["state_dependencies"]
        for name in ("SDK/OrderedWrites", "SDK/TypedStorage", "SDK/CollectionCodecs", "Host/LedgerState"):
            self.assertIn("SorobanLean/" + name + ".lean", deps)
        self.assertEqual({name: digest(ROOT / name) for name in deps}, deps)
        for stage in ("initial", "replay"):
            work = out / stage
            self.assertEqual(statements((work / "state.log").read_text()), self.pins["state_statements"])
            clean = (HERE / "StateProof.lean").read_text()
            self.assertEqual((work / "StateProof.lean").read_text(), clean)
            wrong = work / "WrongLedger.lean"
            old = "emptyAccounts (supply ctx) 0"
            self.assertEqual(clean.count(old), 1)
            self.assertEqual(wrong.read_text(), clean.replace(old, "emptyAccounts (supply ctx) 1"))
            self.assertEqual(report["ledger_control"], dict(status="rejected", changed=digest(wrong),
                                                            rejected=["Ledger.initialize_refines"]))
            log = (work / "wrong-ledger.log").read_text()
            self.assertIn("RecordProof.Ledger.initialize_refines uses [sorryAx]", log)
            self.assertIn("Tactic `rewrite` failed", log)

    def test_receipt(self):
        report = json.loads((out / "report.json").read_bytes())
        self.assertEqual(report["pins"], self.pins)
        self.assertEqual(report["replay"], "passed")
        self.assertEqual(report["status"], "conditional")
        for field in ("sdk_correspondence", "endpoint_correspondence", "production_import_equivalence", "compiled_wasm"):
            self.assertEqual(report[field], "open")
        for stage in ("initial", "replay"):
            work = out / stage
            doc = json.loads((work / "contract.llbc").read_bytes())
            self.assertEqual(adapters(doc), report["extracted_adapters"])
            self.assertEqual(mir_digest(doc), self.pins["mir"])
            self.assertEqual(mir_digest(json.loads((work / "checked.llbc").read_bytes())), self.pins["lowered"])
            self.assertEqual(hashes(work / "Checked"), self.pins["lean"])
            self.assertEqual(digest(work / "callbacks.json"), report["callbacks"])
            self.assertEqual(digest(work / "CodecProof.lean"), self.pins["codec"])
            self.assertEqual(statements((work / "proof.log").read_text()), self.pins["statements"])
            self.assertEqual(statements((work / "codec.log").read_text()), self.pins["codec_statements"])
            self.assertEqual(report["read_dispatch"], "conditional")
            self.assertEqual(report["storage_dispatch"], "conditional")
            self.assertEqual(report["initialize_dispatch"], "conditional")
            expected = {"wrong-supply": ("WrongSupply", "DataKey.TotalSupply 0#i128",
                                          "DataKey.TotalSupply 1#i128", ["initialize_writes"]),
                        "wrong-durability": ("WrongDurability",
                                             "self.storage key soroban_env_common.storage_type.StorageType.Persistent",
                                             "self.storage key soroban_env_common.storage_type.StorageType.Temporary",
                                             ["load_absent", "load_present"]),
                        "wrong-option": ("WrongOption", "match v with\n  | none =>\n    let v1 ← Calls.voidConstant",
                                         "match (none : Option T) with\n  | none =>\n    let v1 ← Calls.voidConstant",
                                         ["publish_some"]),
                        "wrong-key": ("WrongKey", "p DataKey.Accounts", "p DataKey.TotalSupply",
                                      ["read_present", "read_missing", "read_storage_failure"]),
                        "wrong-order": ("WrongOrder", "[ val1, val2, val3, val4 ]", "[ val3, val2, val1, val4 ]",
                                        ["encode_fields", "encode_map_failure"])}
            self.assertEqual(set(report["controls"]), set(expected))
            for label, (module, old, new, laws) in expected.items():
                changed = work / "Checked" / (module + ".lean")
                clean = (work / "Checked/Bound.lean").read_text()
                self.assertEqual(clean.count(old), 1)
                self.assertEqual(changed.read_text(), clean.replace(old, new))
                self.assertEqual(report["controls"][label],
                                 dict(changed=digest(changed), rejected=laws, status="rejected"))
                self.assertEqual((work / (module + "Proof.lean")).read_text(),
                                 (HERE / "Proof.lean").read_text().replace("import Checked.Bound", "import Checked." + module))
                log = (work / (label + ".log")).read_text()
                for law in laws:
                    self.assertIn(f"RecordProof.{law} uses [sorryAx]", log)


if __name__ == "__main__":
    out = Path(sys.argv.pop(1))
    unittest.main()
