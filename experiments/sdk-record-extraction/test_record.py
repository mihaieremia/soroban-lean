"""Structural and independent evidence checks. Pass the paired output directory."""
import json
from pathlib import Path
import sys
import unittest

from lower import expand, USES
from replay import HERE, digest, hashes, mir_digest, sources, statements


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
        doc["translated"]["global_decls"][77]["value"]["Untagged"][0]["Str"] = "rewards"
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

    def test_receipt(self):
        report = json.loads((out / "report.json").read_bytes())
        self.assertEqual(report["pins"], self.pins)
        self.assertEqual(report["replay"], "passed")
        self.assertEqual(report["status"], "conditional")
        for field in ("sdk_correspondence", "endpoint_correspondence", "production_import_equivalence", "compiled_wasm"):
            self.assertEqual(report[field], "open")
        for stage in ("initial", "replay"):
            work = out / stage
            self.assertEqual(hashes(work / "Checked"), self.pins["lean"])
            self.assertEqual(digest(work / "callbacks.json"), report["callbacks"])
            self.assertEqual(digest(work / "CodecProof.lean"), self.pins["codec"])
            self.assertEqual(statements((work / "proof.log").read_text()), self.pins["statements"])
            self.assertEqual(statements((work / "codec.log").read_text()), self.pins["codec_statements"])
            self.assertEqual(report["read_dispatch"], "conditional")
            expected = {"wrong-key": ("WrongKey", "p DataKey.Accounts", "p DataKey.TotalSupply",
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
