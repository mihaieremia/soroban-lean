"""Small gate tests. Full SDK extraction and a Lean mutation are run by check.py --controls."""
from tempfile import TemporaryDirectory
import unittest

import check


class Gates(unittest.TestCase):
    def setUp(self):
        files = [{"id": i, "crate_name": "soroban_sdk",
                  "name": {"Local": f"/registry/soroban-sdk-30.0.0/src/{name}.rs"}}
                 for i, name in enumerate(("storage", "unwrap"))]
        self.decls = []
        for line, method in check.METHODS.items():
            span = {"file_id": int(line == 69), "beg": {"line": line, "col": 4}}
            meta = {"name": [{"Ident": [method.split(".")[-1]]}], "is_local": False,
                    "span": {"Untagged": {"data": span}}}
            self.decls.append({"item_meta": meta, "body": {"Structured": []}})
        for name in ("persistent_set", "instance_set", "temporary_set"):
            self.decls.append({"item_meta": {"name": [{"Ident": [name]}], "is_local": True},
                               "body": {"Structured": []}})
        self.options = dict(include=list(check.INCLUDE), dest_dir="/tmp/a", dest_file="a")
        self.data = {"translated": dict(options=self.options, files=files, fun_decls=self.decls)}
        check.verify_mir(self.data)

    def test_digest(self):
        h = check.mir_digest(self.data)
        self.options.update(dest_dir="/tmp/b", dest_file="b")
        self.assertEqual(h, check.mir_digest(self.data))
        self.decls[0]["body"]["Structured"].append("drift")
        self.assertNotEqual(h, check.mir_digest(self.data))

    def test_opaque(self):
        self.decls[0]["body"] = "Opaque"
        with self.assertRaisesRegex(ValueError, "opaque SDK"):
            check.verify_mir(self.data)

    def test_local_copy(self):
        self.decls[1]["item_meta"]["is_local"] = True
        with self.assertRaisesRegex(ValueError, "missing production"):
            check.verify_mir(self.data)

    def test_wrong_version(self):
        self.data["translated"]["files"][0]["name"]["Local"] = "/registry/soroban-sdk-29/src/storage.rs"
        with self.assertRaisesRegex(ValueError, "unexpected SDK"):
            check.verify_mir(self.data)

    def test_changed_signature(self):
        with TemporaryDirectory() as tmp:
            directory = check.Path(tmp)
            (directory / "TypesExternal_Template.lean").write_text("")
            (directory / "FunsExternal_Template.lean").write_text("axiom " + check.ORACLE + " : Nat")
            with self.assertRaisesRegex(ValueError, "changed external function type"):
                check.externals(directory)

    def test_duplicate_statement(self):
        statement = 'SRBL_THEOREM_TYPE {"name":"test","type":"True"}\n'
        with self.assertRaisesRegex(ValueError, "duplicate theorem type"):
            check.statements(statement * 2)


if __name__ == "__main__":
    unittest.main()
