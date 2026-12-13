"""Corpus, wire encoding and negative controls for the host reference."""
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest

import check


class Reference(unittest.TestCase):
    def test_inventory(self):
        requests = [check.request(*row) for row in check.corpus()]
        self.assertEqual(len(requests), 275)
        self.assertEqual(len(set(requests)), len(requests))
        self.assertEqual(len({line.split()[0] for line in requests}), 12)
        self.assertIn("append - 0 0 255\n", requests)
        self.assertIn("put 255 4294967295 256 -\n", requests)

    def test_strict_observations(self):
        for op, value in [("front", True), ("get", [1]), ("get", -1), ("put", 42),
                          ("insert", [256]), ("len", "Budget.ExceededLimit")]:
            with self.assertRaises(ValueError):
                check.expected(op, value)
        with self.assertRaises(ValueError):
            check.generate([[]])

    def test_wrong_observation_fails_lean(self):
        # The model returns an empty buffer on bytes_new. A different byte must fail.
        observations = ["Object.IndexBounds" for _ in check.corpus()]
        observations[0] = [1]
        _, code = check.generate(observations)
        statement = next(line for line in code.splitlines() if line.startswith("theorem new_0"))
        with TemporaryDirectory() as work:
            source = Path(work) / "Negative.lean"
            source.write_text((check.HERE / "Observe.lean").read_text() +
                              "\nopen HostBytesReference SorobanLean.Host\n" +
                              statement + "\n")
            result = subprocess.run(["lake", "env", "lean", "--root", work, source],
                                    cwd=check.ROOT, capture_output=True, text=True)
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("decide", result.stdout)
            self.assertIn("Bytes.new", result.stdout)


if __name__ == "__main__":
    unittest.main()
