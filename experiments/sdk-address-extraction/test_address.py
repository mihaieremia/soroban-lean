"""Run structural controls on one fresh extraction directory."""
import json
from pathlib import Path
import sys
import unittest

from address_check import verify, COMMON, SDK, GUEST, TARGET


class Controls(unittest.TestCase):
    def setUp(self):
        self.raw = json.loads((directory / "contract.llbc").read_bytes())
        verify(self.raw)
        self.data = self.raw["translated"]

    def find(self, suffix, line, name):
        files = {f["id"]: f["name"]["Local"] for f in self.data["files"] if f}
        for row in filter(None, self.data["fun_decls"]):
            meta = row["item_meta"]
            if meta["name"][-1].get("Ident", [""])[0] != name:
                continue
            data = meta["span"]["Untagged"]["data"]
            if files[data["file_id"]].endswith(suffix) and data["beg"]["line"] == line:
                return row
        self.fail(suffix)

    def test_target(self):
        self.data["target_information"][0]["key"] = "x86_64-unknown-linux-gnu"
        with self.assertRaisesRegex(ValueError, "target"):
            verify(self.raw)

    def test_missing_body(self):
        for suffix, line, name in [(SDK+"address.rs", 114, "try_from_val"),
                                   (GUEST+"guest.rs", 27, "clone"), ("entry.rs", 4, "decode")]:
            with self.subTest(suffix=suffix):
                row = self.find(suffix, line, name)
                body, row["body"] = row["body"], "Opaque"
                with self.assertRaisesRegex(ValueError, "missing address bodies"):
                    verify(self.raw)
                row["body"] = body

    def test_origin(self):
        row = self.find(COMMON+"val.rs", 347, "try_from_val")
        row["item_meta"]["span"]["Untagged"]["generated_from_span"]["beg"]["line"] += 1
        with self.assertRaisesRegex(ValueError, "wrapper macro"):
            verify(self.raw)

    def test_receipt(self):
        row = json.loads((directory / "report.json").read_bytes())
        self.assertEqual(row["target"], TARGET)
        self.assertEqual(row["negative_control"], "rejected")
        self.assertEqual(row["production_import_equivalence"], "open")
        pins = json.loads(Path(__file__).with_name("pins.json").read_bytes())
        self.assertEqual(row["pins"], pins)
        self.assertEqual(len(pins["statements"]), 12)


if __name__ == "__main__":
    directory = Path(sys.argv.pop(1))
    unittest.main()
