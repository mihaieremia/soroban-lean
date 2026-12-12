"""Model candidates must remain separate from host correspondence."""
from pathlib import Path
import tempfile
import unittest

from srbl_core.execution import CheckError
from srbl_core.host import bindings, report


def module(arg=b"\x7e", name=b"a", kind=0):
    types = b"\x01\x60\x01" + arg + b"\x01\x7e"
    entry = b"\x01\x01" + name + b"\x010" + bytes([kind, 0])
    return b"\0asm\1\0\0\0\x01\x06" + types + b"\x02\x07" + entry


class HostTests(unittest.TestCase):
    def inspect(self, data):
        with tempfile.TemporaryDirectory() as work:
            path = Path(work) / "input.wasm"
            path.write_bytes(data)
            return report(path)

    def test_catalog(self):
        data = report()
        self.assertEqual(len(data["imports"]), 200)
        self.assertEqual(data["model_references"], 98)
        self.assertEqual(len({r["name"] for r in data["imports"]}), 200)
        self.assertFalse(any(r["module"] == "t" for r in data["imports"]))

    def test_reference(self):
        data = self.inspect(module())
        self.assertEqual(data["correspondence"], "open")
        self.assertEqual(data["imports"][0]["name"], "require_auth")
        self.assertIn("abbrev require_auth := @SorobanLean.SDK.Invocation.requireAuth", bindings(data))

    def test_unknown_and_mismatched(self):
        for raw, status in ((module(b"\x7f"), "signature_mismatch"), (module(name=b"z"), "unknown")):
            data = self.inspect(raw)
            self.assertEqual(data["imports"][0]["status"], status)
            self.assertNotIn("abbrev", bindings(data))

    def test_invalid(self):
        for raw in (module()[:-1], module(kind=2), b"bad", module() + b"\1\0"):
            with self.assertRaises(CheckError):
                self.inspect(raw)
