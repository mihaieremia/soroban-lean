"""Drift and omission controls for finite SDK codec comparisons."""
from hashlib import sha256
import unittest

import codec_differential as d


class CodecDifferential(unittest.TestCase):
    def setUp(self):
        self.native = "".join(f"envelope {x} {y} 00000001\n" for x, y in d.CASES)
        self.native += "project 00000001 00000001\nwrong_type 00000001\nabsent 00000001\nwrong_payload 00000001\nunknown_tag 00000001\n"
        self.host = "".join(f"30.0.1 30 wasm {x} {y} 00000001 1 1\n" for x, y in d.CASES)
        self.rows, self.probes = d.parse_native(self.native)

    def test_native_incomplete_duplicate_or_changed_probe(self):
        for changed in [self.native.split("\n", 1)[1], self.native.replace("envelope 0 1", "envelope 0 0"),
                        self.native.replace("project", "missing"), self.native.replace("00000001", "00")]:
            with self.assertRaises(d.CheckError):
                d.parse_native(changed)

    def test_host_compares_each_invocation(self):
        d.compare_host(self.rows, self.host, "wasm")
        for changed in [self.host.replace("30.0.1", "30.0.0"), self.host.replace("wasm", "stale", 1),
                        self.host.replace("0 1 00000001", "0 0 00000001", 1),
                        self.host.replace("00000001", "00000002", 1), self.host.split("\n", 1)[1]]:
            with self.assertRaises(d.CheckError):
                d.compare_host(self.rows, changed, "wasm")

    def test_failure_channel_and_probe_subject_are_pinned(self):
        token = sha256(bytes.fromhex("00000001")).hexdigest()
        records = [
            f"30.0.1 30 wasm {int(i >= 3)} {i} {token} " + ("00000001" if i < 4 else "Value.MissingValue")
            for i in range(5)
        ]
        data = "\n".join(records)
        d.compare_probes(self.probes, data, "wasm")
        for changed in [data.replace("MissingValue", "InvalidInput"), data.replace(token, "changed", 1),
                        data.replace("1 3 ", "0 3 "), data.replace("Value.MissingValue", "00000001")]:
            with self.assertRaises(d.CheckError):
                d.compare_probes(self.probes, changed, "wasm")

    def test_probe_driver_rejects_missing_or_ambiguous_patch_sites(self):
        source = (d.HOST / "main.rs").read_text()
        self.assertIn("ScErrorCode::MissingValue", d.probe_driver(source))
        for changed in [source + source, source.replace('"split"', '"other"')]:
            with self.assertRaises(d.CheckError):
                d.probe_driver(changed)

    def test_expected_values_preserve_boundary_bits_and_discriminants(self):
        self.assertIn(str(2**127), d.expected(0, 0))
        self.assertIn(str(2**127 - 1), d.expected(d.MAX, 0))
        self.assertEqual(len({d.expected(x, y) for x, y in d.CASES}), 32)
        generated = d.checks(self.rows, self.probes)
        self.assertEqual(generated.count("#guard agreesOnWire"), 32)
        self.assertEqual(generated.count("#guard rejectsTyped"), 4)
        self.assertEqual(generated.count("#guard projectsTo"), 1)
        self.assertEqual(generated.count("#guard permitBoundary"), 2)


if __name__ == "__main__":
    unittest.main()
