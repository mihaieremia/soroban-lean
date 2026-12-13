"""Corpus, wire encoding and negative controls for vector observations."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

import check


class Reference(unittest.TestCase):
    def test_inventory(self):
        requests = [check.request(*row) for row in check.corpus()]
        self.assertEqual(len(requests), 430)
        self.assertEqual(len(set(requests)), len(requests))
        self.assertEqual(len({line.split()[0] for line in requests}), 17)
        self.assertIn("append - 0 0 4294967295\n", requests)
        self.assertIn("put 0 4294967295 256 -\n", requests)
        for op, data, _ in check.corpus():
            if op == "binary_search":
                self.assertEqual(data, sorted(data))

    def test_strict_observations(self):
        for op, value in [("front", True), ("get", [1]), ("get", -1), ("put", 42),
                          ("insert", [2**32]), ("len", "Budget.ExceededLimit"),
                          ("front", None), ("binary_search", None), ("binary_search", 2**64)]:
            with self.assertRaises(ValueError):
                check.expected(op, value)
        self.assertEqual(check.expected("first_index_of", None), ".void")
        self.assertEqual(check.expected("last_index_of", 0), ".scalar 0")
        with self.assertRaises(ValueError):
            check.generate([[]])

    def test_wrong_search_flag_fails_lean(self):
        # Searching [0] for 0 gives the packed found bit, even at index zero.
        expr = check.expression("binary_search", [0], [0])
        with TemporaryDirectory() as work:
            source = Path(work) / "Negative.lean"
            source.write_text((check.HERE / "Observe.lean").read_text() +
                              "\nopen HostVecReference SorobanLean.Host\n" +
                              f"theorem wrong : {expr} = .scalar 0 := by decide +kernel\n")
            result = subprocess.run(["lake", "env", "lean", "--root", work, source],
                                    cwd=check.ROOT, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("decide", result.stdout)
            self.assertIn("vecBinarySearch", result.stdout)


if __name__ == "__main__":
    unittest.main()
