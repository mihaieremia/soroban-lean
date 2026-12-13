"""Correspondence work remains explicit for every catalog entry and guest import."""
import json
from pathlib import Path
import tempfile
import unittest

from srbl_core.host import bindings, report


def guest(entries):
    types = bytes([2, 96, 1, 126, 1, 126, 96, 1, 127, 1, 126])
    imports = bytes([len(entries)]) + b"".join(bytes([1, ord(mod), 1, 48, 0, index])
                                               for mod, index in entries)
    return b"\0asm\1\0\0\0" + bytes([1, len(types)]) + types + bytes([2, len(imports)]) + imports


class BindingObligations(unittest.TestCase):
    def test_inventory(self):
        result = report()
        work = result["binding_obligations"]
        self.assertEqual(work, json.loads(json.dumps(report()["binding_obligations"])))
        self.assertEqual((work["open"], work["blocked"], work["proved"]), (200, 0, 0))
        self.assertEqual(len({entry["subject_sha256"] for entry in work["entries"]}), 200)
        lean = bindings(result)
        for i, row in enumerate(result["imports"]):
            entry = work["entries"][i]
            self.assertEqual(entry["import_index"], i)
            self.assertEqual(set(entry["required"]), {"host_refinement", *row["limitations"]})
            for alias in entry["aliases"].values():
                self.assertIn(" " + alias.split(".")[-1] + " ", lean)
        self.assertEqual(set(work["required_counts"]), set(work["descriptions"]))
        self.assertEqual(work["required_counts"]["host_refinement"], 200)

    def test_occurrences_and_blockers(self):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "module.wasm"
            path.write_bytes(guest([("a", 0), ("a", 0), ("a", 1), ("z", 0)]))
            data = report(path)
            todo = data["binding_obligations"]
            self.assertEqual(todo["wasm_sha256"], data["wasm_sha256"])
            self.assertEqual((todo["open"], todo["blocked"], todo["proved"]), (2, 2, 0))
            a, b, wrong, unknown = todo["entries"]
            self.assertEqual(a["subject_sha256"], b["subject_sha256"])
            self.assertNotEqual(a["import_index"], b["import_index"])
            self.assertNotEqual(a["subject_sha256"], wrong["subject_sha256"])
            self.assertEqual(wrong["required"], ["signature_mismatch"])
            self.assertEqual(unknown["required"], ["unknown"])
            self.assertNotIn("aliases", wrong)
            self.assertNotIn("aliases", unknown)
            path.write_bytes(guest([]))
            empty = report(path)["binding_obligations"]
            self.assertEqual(empty["entries"], [])
            self.assertNotEqual(todo["sha256"], empty["sha256"])
