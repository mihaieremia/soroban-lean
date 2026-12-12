"""Small parser controls. Run the separate recheck.py to invoke Rust and Lean."""
import unittest

from recheck import compare_trace, observations, parse


LINES = """30.0.1 30 wasm-hash
get_limit - 00000001 - 0 -
set_limit 10 00000001 000000030000000a 4195 -
get_limit - 000000030000000a - 4195 -
set_limit 20 00000001 0000000300000014 4195 -
get_limit - 0000000300000014 - 4195 -
set_limit 0 00000001 0000000300000000 4195 -
get_limit - 0000000300000000 - 4195 -
set_limit 4294967295 00000001 00000003ffffffff 4195 -
get_limit - 00000003ffffffff - 4195 -
announce_limit 42 denied - - -
announce_limit 42 00000001 - - 000000000000000107070707070707070707070707070707070707070707070707070707070707070000000100000000000000010000000f000000054c494d4954000000000000030000002a
get_limit - 00000003ffffffff - 4195 -
"""


class StorageReplayTests(unittest.TestCase):
    def test_exact_trace_and_mutations(self):
        rows = parse(LINES, "wasm-hash")
        self.assertEqual(len(rows), 12)
        for old, new in (("30.0.1", "30.0.0"), ("wasm-hash", "other"),
                         ("4195", "4196"), ("denied", "accepted"), ("4c494d4954", "4c494d4955"),
                         ("0000002a", "0000002b"), ("000000030000000a", "000000030000000b"),
                         ("get_limit - 000000030000000a", "get_limit - 000000030000000b")):
            with self.subTest(field=old), self.assertRaises(ValueError):
                parse(LINES.replace(old, new, 1), "wasm-hash")
        with self.assertRaises(ValueError):
            parse(LINES.strip().rsplit("\n", 1)[0], "wasm-hash")

    def test_compare_sdk_samples(self):
        rows = parse(LINES, "wasm-hash")
        trace = [dict(endpoint="get_limit", args=[], result=None)]
        for value in (10, 20):
            trace += [dict(endpoint="set_limit", args=[value], result=None),
                      dict(endpoint="get_limit", args=[], result=value)]
        compare_trace(rows, trace)
        trace[-1]["result"] = 10
        with self.assertRaises(ValueError):
            compare_trace(rows, trace)

    def test_lean_readback_control(self):
        rows = parse(LINES, "wasm-hash")
        sample = observations(rows)
        self.assertIn("4294967295#u32", sample)
        self.assertIn("255, 255, 255, 255", sample)
        self.assertEqual(sample.count("0, 0, 0, 10]"), 2)
        self.assertEqual(observations(rows, control=True).count("0, 0, 0, 10]"), 1)


if __name__ == "__main__":
    unittest.main()
