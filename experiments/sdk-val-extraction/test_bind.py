"""Schema selection and proof sharing controls."""
import unittest

from bind import render
from srbl_core.type_compiler import parse_type


def schema(*args):
    inputs = [dict(name=f"x{i}", type=parse_type(t)) for i, t in enumerate(args)]
    return dict(version=1, types=[], diagnostics=[], functions=[dict(name="sample", inputs=inputs, outputs=[])])


class Bindings(unittest.TestCase):
    def test_share_exact_codec_only(self):
        source, rows, _ = render(schema("u32", "u32", "Option<i32>", "Option<bool>", "Option<u32>"))
        self.assertEqual(len(rows), 6)
        self.assertEqual(rows["sample::input:0"]["theorem"], rows["sample::input:1"]["theorem"])
        self.assertEqual(source.count("\ntheorem ABIRefinement."), 5)
        self.assertEqual(rows["sample::output:0"]["dependency"], "SDKVal.sdk_unit")
        for i, k in enumerate(("option_i32", "option_bool", "option_u32_composed"), 2):
            self.assertEqual(rows[f"sample::input:{i}"]["dependency"], f"SDKVal.sdk_{k}")
        self.assertTrue(all(r["status"] == "candidate" for r in rows.values()))

    def test_guest_specialization(self):
        source, rows, _ = render(schema("Address", "bool", "Option<Address>", "Address"), address=True)
        self.assertEqual(source.count("\ntheorem ABIRefinement."), 1)
        for i in (0, 3):
            self.assertEqual(rows[f"sample::input:{i}"]["dependency"], "AddressProof.sdk_address")
        for slot in ("input:1", "input:2", "output:0"):
            self.assertEqual(rows["sample::" + slot]["status"], "open")

    def test_unsupported_dictionary_remains_open(self):
        _, rows, _ = render(schema("Address", "i128", "Option<u64>", "Vec<bool>"))
        for i in range(4):
            slot = rows[f"sample::input:{i}"]
            self.assertEqual(slot["status"], "open")
            self.assertNotIn("theorem", slot)

    def test_ambiguous_void(self):
        for ty in ("Option<()>", "Option<Option<bool>>", "Option<Val>"):
            with self.subTest(ty=ty), self.assertRaisesRegex(ValueError, "Void"):
                render(schema(ty))

    def test_no_partial_inventory(self):
        s = schema("bool")
        s["functions"] *= 2
        with self.assertRaisesRegex(ValueError, "duplicate endpoint"):
            render(s)
        with self.assertRaisesRegex(ValueError, "unresolved codec schema"):
            render(dict(schema("bool"), diagnostics=["opaque method"]))


if __name__ == "__main__":
    unittest.main()
