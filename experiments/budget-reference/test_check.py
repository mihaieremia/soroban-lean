"""Recheck the extraction boundary against an existing successful run."""
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

from check import check_model, check_translation
from srbl_core.execution import CheckError


class Boundary(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.modules = self.root / "EndpointScan"
        self.modules.mkdir()
        for name in ("Types.lean", "Funs.lean"):
            shutil.copyfile(RUN / "lean/EndpointScan" / name, self.modules / name)
        for template in RUN.glob("*_Template.lean"):
            shutil.copyfile(template, self.modules / template.name)
        check_translation(self.modules)
        check_model(RUN / "model.rs")

    def test_source_change(self):
        path = self.root / "model.rs"
        path.write_bytes((RUN / "model.rs").read_bytes() + b"\n")
        with self.assertRaises(CheckError):
            check_model(path)

    def test_new_primitive(self):
        with (self.modules / "FunsExternal_Template.lean").open("a") as out:
            out.write("axiom another : Nat\n")
        with self.assertRaises(CheckError):
            check_translation(self.modules)

    def test_missing_evaluator(self):
        (self.modules / "Funs.lean").write_text("")
        with self.assertRaises(CheckError):
            check_translation(self.modules)


if __name__ == "__main__":
    RUN = Path(sys.argv.pop(1))
    unittest.main()
