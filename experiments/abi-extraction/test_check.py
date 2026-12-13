"""Portable controls for the ABI extraction boundary."""
import json
import unittest

from check import HERE, MACROS, METHODS, disambiguate, statements, verify_mir, verify_sources


def example():
    files = [{"id": name, "name": {"Local": f"/registry/soroban-env-common-30.0.0/src/{name}"},
              "crate_name": "soroban_env_common"} for name in [*METHODS, "wrapper_macros.rs"]]
    functions = []
    for path, methods in METHODS.items():
        for name, lines in methods.items():
            for n in lines:
                span = {"data": {"file_id": path, "beg": {"line": n}}}
                if name in MACROS:
                    span["generated_from_span"] = {"file_id": "wrapper_macros.rs", "beg": {"line": MACROS[name]}}
                functions.append({"item_meta": {"is_local": False, "name": [{"Ident": [name, 0]}],
                                                "span": {"Untagged": span}},
                                  "body": {"Structured": {}}})
    return {"translated": {"fun_decls": functions, "files": files, "options": {
        "dest_dir": "one", "dest_file": "one/abi.llbc"}}}


class Check(unittest.TestCase):
    def test_origins(self):
        verify_mir(example(), "30.0.0")
        for change in ("local", "opaque", "duplicate", "missing", "macro", "version"):
            with self.subTest(change=change):
                data = example()
                functions = data["translated"]["fun_decls"]
                if change == "local":
                    functions[0]["item_meta"]["is_local"] = True
                elif change == "opaque":
                    functions[0]["body"] = "Opaque"
                elif change == "duplicate":
                    functions.append(functions[0])
                elif change == "missing":
                    functions.pop()
                elif change == "macro":
                    spans = [f["item_meta"]["span"]["Untagged"] for f in functions]
                    next(s["generated_from_span"] for s in spans if "generated_from_span" in s)["beg"]["line"] += 1
                with self.assertRaises(ValueError):
                    verify_mir(data, "30.0.1" if change == "version" else "30.0.0")

    def test_binding(self):
        data = example()
        expected = verify_mir(data, "30.0.0")
        data["translated"]["options"].update(dest_dir="two", dest_file="two/abi.llbc")
        self.assertEqual(expected, verify_mir(data, "30.0.0"))
        data["translated"]["fun_decls"][0]["body"]["Structured"]["changed"] = True
        self.assertNotEqual(expected, verify_mir(data, "30.0.0"))

    def test_bool_name(self):
        wrapper = b"soroban_env_common.val.Bool"
        raw = (wrapper + b" : Bool\n") * 5
        self.assertEqual(disambiguate(raw), (wrapper + b"Val : Bool\n") * 5)
        for invalid in [raw + wrapper, b"", disambiguate(raw)]:
            with self.assertRaises(ValueError):
                disambiguate(invalid)

    def test_pins(self):
        pins = json.loads((HERE / "pins.json").read_text())
        verify_sources(pins)
        pins["sources"]["experiments/abi-extraction/abi.rs"] = "0" * 64
        with self.assertRaises(ValueError):
            verify_sources(pins)
        row = 'SRBL_THEOREM_TYPE {"name":"AbiCheck.packed_u","type":"True"}\n'
        self.assertNotEqual(statements(row), pins["statements"])
        with self.assertRaises(ValueError):
            statements(row + row)


if __name__ == "__main__":
    unittest.main()
