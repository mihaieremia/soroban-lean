"""Portable rejection controls for production deadline extraction."""
import unittest

from check import LEDGER, METHODS, mir_digest, pins, statements, verify_mir, verify_sources


def example():
    return {"translated": {
        "files": [{"id": 0, "name": {"Local": "/registry/" + LEDGER},
                   "crate_name": "soroban_env_host"}],
        "fun_decls": [{"item_meta": {
            "name": [{"Ident": [key, 0]}], "is_local": False,
            "span": {"Untagged": {"data": {"file_id": 0, "beg": {"line": line}}}}},
            "body": {"Structured": {}}} for key, line in METHODS.items()]}}


class Check(unittest.TestCase):
    def test_external_bodies(self):
        self.assertEqual(verify_mir(example()), METHODS)
        for field in ("local", "opaque", "missing", "duplicate", "changed"):
            with self.subTest(field=field):
                data = example()
                functions = data["translated"]["fun_decls"]
                if field == "local":
                    functions[0]["item_meta"]["is_local"] = True
                elif field == "opaque":
                    functions[0]["body"] = "Opaque"
                elif field == "missing":
                    functions.pop()
                elif field == "duplicate":
                    functions.append(functions[0])
                else:
                    data["translated"]["files"][0]["name"]["Local"] = "/local/ledger_info.rs"
                with self.assertRaises(ValueError):
                    verify_mir(data)

    def test_mir_binding(self):
        data = example()
        options = {"dest_dir": "one", "dest_file": "one/ledger.llbc"}
        data["translated"]["options"] = options
        original = mir_digest(data)
        options.update(dest_dir="two", dest_file="two/ledger.llbc")
        self.assertEqual(mir_digest(data), original)
        data["translated"]["fun_decls"][0]["body"]["Structured"]["changed"] = True
        self.assertNotEqual(mir_digest(data), original)

    def test_pins(self):
        locked = pins()
        verify_sources(locked)
        locked["sources"]["experiments/host-extraction/ledger.rs"] = "0" * 64
        with self.assertRaises(ValueError):
            verify_sources(locked)

    def test_statements(self):
        row = 'SRBL_THEOREM_TYPE {"name":"Deadline.max_checked","type":"True"}\n'
        self.assertNotEqual(statements(row), pins()["statements"])
        with self.assertRaises(ValueError):
            statements(row + row)


if __name__ == "__main__":
    unittest.main()
