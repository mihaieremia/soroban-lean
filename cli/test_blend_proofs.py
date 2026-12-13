"""Portable controls for scoped, pin-checked Blend source projections."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

from srbl_core import blend_proofs as blend
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError, digest


class BlendProjections(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        base = Path(temp.name).resolve()
        src = base / "src.rs"
        src.write_text("fn get_admin() {}")
        self.source = src
        directory = base / "pkg" / "body-1"
        folder = directory / "EndpointScan"
        folder.mkdir(parents=True)
        self.artifact = folder / "Funs.lean"
        files = {
            "TypesExternal_Template": "axiom Ext : Type\n",
            "Types": "namespace pool\nend pool\n",
            "FunsExternal_Template": "open pool\naxiom Ext.read : Ext → Ext\n",
            "Funs": "noncomputable section\nnamespace pool\ndef get_admin (e : Ext) := Ext.read e\nend pool\n",
        }
        for name, text in files.items():
            (folder / (name + ".lean")).write_text(text)
        (directory / "contract.llbc").write_text("{}")
        self.pins = {str(f.relative_to(directory)): digest(f) for f in directory.rglob("*") if f.is_file()}
        root = dict(file="src.rs", line=1, path="pool::get_admin")
        evidence = dict(mode="native", rust=root["path"], file="src.rs", line=1, missing_function_ids=[],
                        lean=["pool.get_admin"], artifact=str(self.artifact), unresolved_calls=0)
        method = dict(name="get_admin", abi=dict(name="get_admin"), status="translated", evidence=[evidence],
                      generated_roots=[root])
        attempt = dict(lean=str(self.artifact), mode="native", status="generated", artifacts=self.pins)
        package = dict(endpoints=[method], attempts=[attempt], wasm=dict(path=str(directory.parent / "pkg.wasm")))
        self.scan = dict(workspace=str(base), packages=dict(pool=package))
        self.endpoint = dict(translation="translated", abi_sha256=fingerprint(method["abi"]),
                             source=dict(file="src.rs", source_sha256=digest(src)),
                             closure=dict(status="complete", helpers=[], root=root))
        pins = dict(zip(blend._HASHES, map(blend._hash, files.values())))
        self.expected = blend._pin(self.endpoint, pins)

    def candidates(self):
        with patch.dict(blend._PINNED, {"pool::get_admin": self.expected}):
            return blend.candidates(self.scan, "pool::get_admin", None, self.endpoint)

    def test_external_functions_are_parameters(self):
        result, = self.candidates()
        self.assertIn("class SDK where", result["prelude"])
        self.assertNotIn("axiom", result["prelude"])
        self.assertIn("def get_admin (e : Ext) := Ext.read e", result["prelude"])
        self.assertIn("∀ [host : SDK]", result["statement"])
        self.assertIn("storage.ADMIN_KEY", result["statement"])
        self.assertIn("pool.get_admin e = ok value", result["statement"])
        self.assertEqual(result["bindings"]["funs_sha256"], digest(self.artifact))

    def test_repinning_modified_module_is_insufficient(self):
        self.artifact.write_text(self.artifact.read_text() + "\n")
        with self.assertRaisesRegex(CheckError, "changed Blend extraction"):
            self.candidates()
        self.pins["EndpointScan/Funs.lean"] = digest(self.artifact)
        with self.assertRaisesRegex(CheckError, "no pinned binding"):
            self.candidates()

    def test_changed_source_refused(self):
        self.source.write_text("fn changed() {}")
        with self.assertRaisesRegex(CheckError, "changed Blend method"):
            self.candidates()

    def test_conditional_and_wrong_dispatcher_excluded(self):
        self.endpoint["translation"] = "adapter_required"
        self.assertEqual(self.candidates(), [])
        self.endpoint["translation"] = "translated"
        self.endpoint["closure"]["root"] = dict(path="other")
        with self.assertRaisesRegex(CheckError, "unique Blend dispatcher"):
            self.candidates()

    def test_unresolved_call_requires_concrete_callback(self):
        graph = dict(status="partial", generated=[],
                     unresolved=["pool::storage::get_persistent_default: 1 unresolved calls"])
        dictionary = "storage.get_res_list.closure.Insts.CoreOpsFunctionFnOnceTupleVecAddress"
        funs = (f"def {dictionary}.call_once ... call_once := {dictionary}.call_once }} "
                "none => coreopsfunctionFnOnceFTupleVInst.call_once default () "
                f"def storage.get_res_list ... storage.get_persistent_default ... {dictionary} e s e")
        pin = blend._resolve_default("pool::get_reserve_list", graph, funs)
        self.assertEqual(len(pin), 64)
        with self.assertRaisesRegex(CheckError, "unresolved default"):
            blend._resolve_default("pool::get_reserve_list", graph, funs.replace("call_once :=", "ignored :="))
