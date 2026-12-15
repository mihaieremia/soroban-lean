"""Offline design requirements bind the full document and fail closed on ambiguity."""
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from srbl_core.design import infer
from srbl_core.execution import CheckError, digest
from srbl_core.spec_input import compile_spec


def endpoint(name, *args):
    return dict(name=name, abi=dict(name=name, inputs=[dict(name=arg, type="u32") for arg in args],
                                   outputs=["u32"]))


class DesignTests(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.document = Path(temp.name) / "DESIGN.md"
        self.out = self.document.parent / "draft"
        self.scan = self.document.parent / "report.json"
        self.data = dict(status="completed", packages={"cap-state": dict(status="discovered",
                         endpoints=[endpoint("init", "demand"), endpoint("step", "state", "limit")])})

    def generate(self, source, scan=True):
        self.document.write_text(source)
        self.scan.write_text(json.dumps(self.data))
        result = infer(self.document, self.out, self.scan if scan else None)
        self.assertEqual(result, json.loads((self.out / "design.json").read_text()))
        self.assertEqual(result["spec_sha256"], digest(self.out / "spec.json"))
        spec = json.loads((self.out / "spec.json").read_text())
        self.assertFalse(spec["infer"])
        return result, compile_spec(spec, self.data)[0]

    def test_requirements(self):
        report, rules = self.generate("# Requirements\n\n- `step` must return the smaller input.\n"
                                      "2. cap-state::step: On representable inputs, return the sum.\n")
        self.assertEqual(report["exit_code"], 0)
        self.assertEqual(report["drafted"], 2)
        self.assertEqual(report["scan_sha256"], digest(self.scan))
        self.assertEqual(report["document_sha256"], digest(self.document))
        self.assertEqual(report["citations"][0]["quote"], "- `step` must return the smaller input.")
        self.assertEqual(list(rules), [("cap-state", "step")])
        first, second = rules["cap-state", "step"]
        self.assertTrue(first["locked"])
        self.assertEqual([first["operation"], second["operation"]], ["min", "add"])
        self.assertIn("DESIGN.md#L3", first["source"])
        self.assertIn(digest(self.document), first["description"])

    def test_invariant(self):
        report, rules = self.generate("init initializes and step preserves state at most 100.")
        self.assertEqual(report["exit_code"], 0)
        self.assertEqual(rules["cap-state", "init"][0]["invariant"]["phase"], "initialization")
        self.assertEqual(rules["cap-state", "step"][0]["invariant"]["max"], 100)

    def test_named_arguments(self):
        report, rules = self.generate("step: must return the minimum of limit and state.\n"
                                      "step returns the maximum of state and demand.")
        self.assertEqual(report["open"], 1)
        first, second = rules["cap-state", "step"]
        self.assertEqual(first["operation"], "min")
        self.assertIn("unsupported", second)

    def test_document_pin(self):
        line = "cap-state::step returns the smaller input."
        first, _ = self.generate("# Alpha\n" + line)
        self.out = self.out.parent / "revision"
        second, _ = self.generate("# Beta\n" + line)
        self.assertNotEqual(first["spec_sha256"], second["spec_sha256"])

    def test_no_weakened_properties(self):
        report, rules = self.generate("step returns the larger input.\nstep must not return the smaller input.\n"
                                      "step returns the smaller input if enabled.\nMissing requirements.\n"
                                      "init returns the larger input.\nunknown returns the smaller input.\n"
                                      "init initializes and step preserves wrong at most 10.")
        self.assertEqual(report["exit_code"], 3)
        self.assertEqual(report["open"], 6)
        first, *rest = rules["cap-state", "step"]
        self.assertEqual(first["operation"], "max")
        self.assertTrue(all("unsupported" in r for r in rest))
        self.assertEqual(len(rest), 6)

    def test_ambiguity(self):
        self.data["packages"]["other"] = self.data["packages"]["cap-state"]
        report, rules = self.generate("step returns the smaller input.")
        self.assertIn("ambiguous", report["diagnostics"][0])
        self.assertTrue(all("unsupported" in values[0] for values in rules.values()))

    def test_no_scan(self):
        report, rules = self.generate("`cap-state::step`: Return the smaller input.\n"
                                      "step returns the larger input.", scan=False)
        self.assertIsNone(report["scan_sha256"])
        self.assertEqual(report["open"], 1)
        self.assertEqual(rules["cap-state", "step"][0]["operation"], "min")
        self.assertIn("unsupported", rules["cap-state", "step"][1])

    def test_preserve_outputs(self):
        self.document.write_text("# Empty\n")
        with self.assertRaises(CheckError):
            infer(self.document, self.out)
        self.generate("step returns the smaller input.")
        before = digest(self.out / "spec.json")
        self.document.write_text("cap-state::step returns the larger input.")
        with self.assertRaises(CheckError):
            infer(self.document, self.out)
        self.assertEqual(before, digest(self.out / "spec.json"))

    def test_partial_scan(self):
        self.data["status"] = "incomplete"
        with self.assertRaisesRegex(CheckError, "completed"):
            self.generate("step returns the smaller input.")
