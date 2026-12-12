"""Integrity checks that require no Comet sources or Rust dependencies."""
import json
from pathlib import Path
import tempfile
import unittest

from benchmarks.recheck.comet.check import HERE, LOCK, declaration, digest, statement


class CometChecks(unittest.TestCase):
    def test_locked_bindings(self):
        self.assertEqual(digest(HERE / "Bindings.lean.in"), LOCK["bindings_sha256"])

    def test_locked_statement(self):
        changed = "SRBL_THEOREM_TYPE " + json.dumps({"name": LOCK["theorem"], "type": "True"})
        with self.assertRaisesRegex(ValueError, "statement changed"):
            statement(changed)
        for log in ("", changed.replace(LOCK["theorem"], "other"), f"{changed}\n{changed}"):
            with self.assertRaisesRegex(ValueError, "wrong getter theorem"):
                statement(log)

    def test_unique_declaration(self):
        with tempfile.TemporaryDirectory() as work:
            lean = Path(work) / "Funs.lean"
            source = "def getter := 42\n\n"
            lean.write_text(source)
            self.assertEqual(declaration(lean, "getter"), source.strip())
            for content in (source.replace("getter", "getters"), source * 2):
                lean.write_text(content)
                with self.assertRaisesRegex(ValueError, "missing or ambiguous"):
                    declaration(lean, "getter")
