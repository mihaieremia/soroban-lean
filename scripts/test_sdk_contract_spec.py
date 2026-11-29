#!/usr/bin/env python3
"""Check SDK contractspecv0 binding using Stellar CLI's actual XDR decoder."""

from hashlib import sha256
from struct import pack
import unittest

from wasm_inspect import bind_contract_spec


def spec_function(name: bytes, arity: int = 1) -> bytes:
    padded_name = name.ljust((len(name) + 3) // 4 * 4, b"\0")
    # FunctionV0 with no docs, U32 inputs named x, and a void return.
    return (pack(">III", 0, 0, len(name)) + padded_name + pack(">I", arity)
            + pack(">IIII", 0, 1, 0x78000000, 4) * arity + pack(">I", 0))


SPEC = spec_function(b"echo")
EXPORT = {"name": "echo", "index": 0, "defined": True, "parameters": ["i64"], "result": "i64"}


def binding(sections: list[bytes], exports: list[dict]) -> dict:
    return bind_contract_spec({"contractspec_v0": [spec.hex() for spec in sections],
                               "function_exports": exports}, "Example")


class ContractSpecBinding(unittest.TestCase):
    def test_void_return_uses_val(self):
        report = binding([SPEC], [EXPORT])
        self.assertEqual(report["sha256"], sha256(SPEC).hexdigest())
        function = report["entries"][0]["function_v0"]
        self.assertEqual(function["inputs"][0]["type"], "u32")
        self.assertEqual(function["outputs"], [])

    def test_rejects_missing_duplicate_or_malformed_section(self):
        for sections, error in [([], "found 0"), ([SPEC, SPEC], "found 2"),
                                ([b""], "empty contractspecv0"),
                                ([SPEC + b"\0"], "invalid contractspecv0 XDR")]:
            with self.subTest(error=error), self.assertRaisesRegex(ValueError, error):
                binding(sections, [EXPORT])

    def test_rejects_duplicate_missing_or_undocumented_function(self):
        with self.assertRaisesRegex(ValueError, "duplicate contractspecv0 function"):
            binding([SPEC + SPEC], [EXPORT])
        with self.assertRaisesRegex(ValueError, "without Wasm exports"):
            binding([SPEC], [])
        with self.assertRaisesRegex(ValueError, "without contractspecv0 entries"):
            binding([SPEC], [EXPORT, {**EXPORT, "name": "extra", "index": 1}])

    def test_rejects_missing_or_mismatched_wasm_operands(self):
        for change in [{"parameters": []}, {"parameters": ["i32"]}, {"result": None},
                       {"result": "i32"}, {"defined": False}]:
            with self.subTest(change=change), self.assertRaisesRegex(ValueError, "incompatible Soroban Wasm signature"):
                binding([SPEC], [{**EXPORT, **change}])


if __name__ == "__main__":
    unittest.main()
