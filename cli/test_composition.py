"""Portable controls for the optional cross-contract source links."""
import json
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError
from srbl_core.suite import composition_links


class Composition(unittest.TestCase):
    def setUp(self):
        suite = Path(__file__).resolve().parents[1] / "examples/two-contract/linked/suite.json"
        self.manifest = json.loads(suite.read_text())
        self.rows = [dict(id=i, path="protocol::" + name, local=True, body_available=True, calls=[],
                          unresolved_calls=0, lean_candidates=["protocol." + name])
                     for i, name in enumerate(("add", "accept", "initial", "transaction"))]
        self.rows[-1]["calls"] = [0, 1]

    def links(self):
        with tempfile.TemporaryDirectory() as work:
            return composition_links(self.manifest, Path(work), {"kernel": self.rows})

    def test_both_roots_required(self):
        self.assertEqual(self.links()["symbols"]["caller"], "protocol.accept")
        for missing in (0, 1):
            self.rows[-1]["calls"] = [1 - missing]
            with self.assertRaisesRegex(CheckError, "both Rust roots"):
                self.links()

    def test_ambiguous_source(self):
        self.rows[0]["lean_candidates"].append("different.add")
        with self.assertRaisesRegex(CheckError, "unique span"):
            self.links()

    def test_unsupported_boundary(self):
        self.rows[-1]["unresolved_calls"] = 1
        with self.assertRaisesRegex(CheckError, "unsupported call"):
            self.links()

    def test_fresh_branches(self):
        roles = self.manifest["composition"]["obligations"]
        roles["rollback"] = roles["success"]
        with self.assertRaisesRegex(CheckError, "four distinct"):
            self.links()
        del roles["rollback"]
        with self.assertRaisesRegex(CheckError, "composition obligations"):
            self.links()
