"""Negative controls over a fresh SDK Val extraction, without repeating compilation."""
import argparse
import copy
import json
from pathlib import Path
import unittest

import check


class Evidence(unittest.TestCase):
    def setUp(self):
        self.data = copy.deepcopy(DATA)
        self.doc = self.data["translated"]

    def test_metadata_alias(self):
        original = copy.deepcopy(self.data)
        self.assertEqual(check.mir_digest(check.alias(self.data)), PINS["aliased_mir"])
        self.assertEqual(original, self.data)
        self.assertEqual(check.mir_digest(self.data), PINS["mir"])

    def test_macro_origin_changed(self):
        for f in self.doc["fun_decls"]:
            if f and f["item_meta"]["name"][-1].get("Ident") == ["try_from_val", 0]:
                span = f["item_meta"]["span"]["Untagged"]["generated_from_span"]
                if span:
                    span["beg"]["line"] = 0
                    break
        with self.assertRaises((ValueError, KeyError)):
            check.verify_mir(self.data)

    def test_opaque_implementation(self):
        f = next(f for f in self.doc["fun_decls"] if f and
                 f["item_meta"]["name"][-1].get("Ident") == ["into_val", 0])
        f["body"] = "Opaque"
        with self.assertRaisesRegex(ValueError, "opaque"):
            check.verify_mir(self.data)

    def test_target_changed(self):
        self.doc["target_information"][0]["key"] = "wasm32v1-none"
        with self.assertRaisesRegex(ValueError, "target"):
            check.verify_mir(self.data)

    def test_missing_body(self):
        self.doc["fun_decls"] = [f for f in self.doc["fun_decls"] if f and
                                f["item_meta"]["name"][-1].get("Ident") != ["from_val", 0]]
        with self.assertRaisesRegex(ValueError, "missing"):
            check.verify_mir(self.data)

    def test_certificate(self):
        check.verify_mir(self.data)
        report = json.loads((OUT / "report.json").read_text())
        self.assertEqual(report["pins"], PINS)
        self.assertEqual(report["negative_control"], "rejected")
        self.assertEqual(report["production_import_equivalence"], "open")
        self.assertEqual(report["wasm_correspondence"], "open")
        logs = check.statements((OUT / (OUT.name + "-proof.log")).read_text())
        self.assertEqual(logs, PINS["statements"])
        for name in check.FAMILIES:
            self.assertIn("SDKVal.sdk_" + name, logs)
        for name in ("witnessed", "option_encode_generic", "option_decode_generic",
                     "option_requires_nonvoid", "option_unit_collision", "option_refines",
                     "option_none", "option_some", "sdk_option_bool", "sdk_option_i32",
                     "sdk_option_u32_composed"):
            self.assertIn("SDKVal." + name, logs)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("out", type=Path)
    OUT = parser.parse_args().out.resolve()
    DATA = json.loads((OUT / "contract.llbc").read_bytes())
    PINS = json.loads((check.HERE / "pins.json").read_text())
    unittest.main(argv=["test_check"])
