"""Portable controls for Comet's source-bound projection templates."""
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from srbl_core import comet_proofs as comet
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError, digest


class CometProofs(unittest.TestCase):
    def setUp(self):
        temp = TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        base = Path(temp.name).resolve()
        src = base / "src"
        src.mkdir()
        (src / "contract.rs").write_text("fn get_controller() { read_controller() }")
        (src / "helper.rs").write_text("fn read_controller() {}")
        package, name, helpers, _ = comet._paths("get_controller")
        self.target = package + "::get_controller"
        self.artifact = base / "scan" / "native" / "EndpointScan" / "Funs.lean"
        self.artifact.parent.mkdir(parents=True)
        self.artifact.write_text(f"def {helpers[0]} := true\n\ndef {name} := {helpers[0]}\n")
        llbc = self.artifact.parent.parent / "contract.llbc"
        llbc.write_text("{}")
        root = dict(path="contracts::c_pool::comet::get_controller", file="src/contract.rs", line=1)
        helper = dict(file="src/helper.rs", span={"line": 1}, path="contracts::c_pool::metadata::read_controller",
                      source_sha256=digest(src / "helper.rs"))
        self.linked = [dict(local=True, body_available=True, id=1, calls=[2], file=root["file"], span={"line": 1},
                            path=root["path"], lean_candidates=[package + "." + name]),
                       dict(local=True, body_available=True, id=2, calls=[], file=helper["file"], span=helper["span"],
                            path=helper["path"], lean_candidates=[package + "." + helpers[0]])]
        evidence = dict(mode="native", origin="crate", rust=root["path"], file=root["file"], line=1, span={"line": 1},
                        lean=self.linked[0]["lean_candidates"], llbc_id=1, unresolved_calls=0,
                        missing_function_ids=[], artifact=str(self.artifact))
        self.abi = dict(name="get_controller")
        ep = dict(name="get_controller", status="translated", evidence=[evidence], generated_roots=[root], abi=self.abi)
        self.pins = {"contract.llbc": digest(llbc), "EndpointScan/Funs.lean": digest(self.artifact)}
        attempt = dict(mode="native", lean=str(self.artifact), status="generated", artifacts=self.pins)
        project = dict(endpoints=[ep], attempts=[attempt], wasm=dict(path=str(base / "scan" / "contract.wasm")))
        self.scan = dict(workspace=str(base), packages={package: project})
        self.endpoint = dict(translation="translated", abi_sha256=fingerprint(self.abi),
                             source=dict(file=root["file"], source_sha256=digest(src / "contract.rs")),
                             closure=dict(status="complete", root=root, helpers=[helper]))
        self.record = dict(entrypoints=[self.target])
        self.template_pin = fingerprint(comet._definitions(self.artifact.read_text(), helpers + [name]))

    def candidates(self):
        with patch.object(comet, "link_sources", return_value=self.linked):
            return comet.candidates(self.scan, self.target, self.record, self.endpoint)

    def test_exact_definition_pin_and_bound_native_inputs(self):
        with self.assertRaisesRegex(CheckError, "unrecognized Comet"):
            self.candidates()
        with patch.dict(comet._PINS, get_controller=self.template_pin):
            item, = self.candidates()
            self.assertEqual(item["bindings"]["definitions_sha256"], self.template_pin)
            self.assertEqual(item["bindings"]["funs_sha256"], digest(self.artifact))
            self.assertEqual(item["scope"], "source")
            self.assertIn(self.artifact.read_text().strip(), item["prelude"])
            self.assertIn("get_controller", item["statement"])
            self.artifact.write_text(self.artifact.read_text().replace("true", "false"))
            with self.assertRaisesRegex(CheckError, "changed Comet extraction evidence"):
                self.candidates()
            self.pins["EndpointScan/Funs.lean"] = digest(self.artifact)
            with self.assertRaisesRegex(CheckError, "unrecognized Comet"):
                self.candidates()

    def test_helper_call_required(self):
        self.linked[0]["calls"] = []
        with self.assertRaisesRegex(CheckError, "helper edge"):
            self.candidates()

    def test_changed_helper_file(self):
        (Path(self.scan["workspace"]) / "src/helper.rs").write_text("fn read_controller() { 1 }")
        with self.assertRaisesRegex(CheckError, "source file"):
            self.candidates()

    def test_incomplete_graph_and_changed_abi(self):
        self.endpoint["closure"]["status"] = "partial"
        with self.assertRaisesRegex(CheckError, "incomplete native"):
            self.candidates()
        self.endpoint["closure"]["status"] = "complete"
        self.abi["outputs"] = ["u32"]
        with self.assertRaisesRegex(CheckError, "changed ABI"):
            self.candidates()

    def test_missing_duplicate_and_conditional(self):
        for text in ("", "def read := true\ndef read := false"):
            with self.assertRaises(CheckError):
                comet._definitions(text, ["read"])
        self.endpoint["translation"] = "adapter_required"
        self.endpoint["codec_translation"] = {"status": "conditional"}
        self.assertEqual(self.candidates(), [])

    def test_templates_cover_exactly_native_methods(self):
        self.assertEqual(len(comet._PINS), 10)
        self.assertEqual(comet._PINS.keys(), comet._HELPERS.keys())
        for name in comet._HELPERS:
            _, root, helpers, constants = comet._paths(name)
            item = comet._template(name, {})
            self.assertIn(root + " ()", item["statement"])
            self.assertTrue(helpers)
            self.assertEqual(bool(constants), name in comet._TTL)
            self.assertNotIn("sorry", item["proof"])
