import copy
from pathlib import Path
import tempfile
import unittest

from srbl_core import native_codec
from srbl_core.evidence import fingerprint
from srbl_core.execution import CheckError, digest, write_json


class NativeCodec(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.path = Path(temp.name) / "schema.json"
        option = dict(kind="Option", args=["bool"])
        schema = dict(functions=[dict(name="flag", inputs=[dict(type=option)], outputs=["u64"])])
        write_json(self.path, schema)
        self.model = dict(schema_sha256=fingerprint(schema), statements={"lemma": "a"}, proof="model",
                          abi_codecs={"flag::input:0": "codec1", "flag::output:0": "codec2"})
        self.pins = dict(statements={"SDKVal.sdk_option_bool": "b", "SDKVal.sdk_bool": "c"})
        self.data = dict(format="srbl-sdk-abi-refinement-v1", status="conditional", replay="passed",
                         source_correspondence="open", compiled_wasm="open", production_host="open",
                         schema_sha256=digest(self.path), codec_statements={"lemma": "a"},
                         codec_source_sha256="model", statements={"binding": "d"},
                         slots={"flag::input:0": dict(codec="codec1", type=option, status="conditional",
                             dependency="SDKVal.sdk_option_bool", dependency_sha256="b",
                             theorem="binding", statement_sha256="d"),
                             "flag::output:0": dict(codec="codec2", type="u64", status="open", reason="unknown")})

    def test_guest_target_and_exact_address_dictionary(self):
        schema = native_codec.read(self.path)
        schema["functions"][0]["inputs"][0]["type"] = "Address"
        write_json(self.path, schema)
        self.model.update(schema_sha256=fingerprint(schema))
        self.data.update(schema_sha256=digest(self.path), target="wasm32v1-none")
        self.pins["statements"]["AddressProof.sdk_address"] = "b"
        row = self.data["slots"]["flag::input:0"]
        row.update(type="Address", dependency="AddressProof.sdk_address")
        native_codec.validate(self.data, self.path, self.model, self.pins, True)
        with self.assertRaisesRegex(CheckError, "target"):
            native_codec.validate(self.data, self.path, self.model, self.pins)
        row.update(dependency="SDKVal.sdk_option_bool")
        with self.assertRaisesRegex(CheckError, "wrong guest"):
            native_codec.validate(self.data, self.path, self.model, self.pins, True)
        del self.data["target"]
        with self.assertRaisesRegex(CheckError, "target"):
            native_codec.validate(self.data, self.path, self.model, self.pins, True)

    def test_require_complete_slots_and_exact_replay(self):
        native_codec.validate(self.data, self.path, self.model, self.pins)
        for change in (
                lambda d: d["slots"].pop("flag::output:0"),
                lambda d: d["slots"]["flag::input:0"].update(type="bool"),
                lambda d: d["slots"]["flag::input:0"].update(dependency="SDKVal.sdk_bool", dependency_sha256="c"),
                lambda d: d["slots"]["flag::output:0"].update(theorem="binding"),
                lambda d: d.update(codec_source_sha256="changed"),
                lambda d: d.update(replay="skipped"),
                lambda d: d.update(production_host="proved"),
                lambda d: d["statements"].update(binding="changed"),
                lambda d: d["codec_statements"].update(lemma="changed")):
            data = copy.deepcopy(self.data)
            change(data)
            with self.assertRaises(CheckError):
                native_codec.validate(data, self.path, self.model, self.pins)

    def test_inspection_tracks_native_proof_files(self):
        from srbl_core.correspondence import inspect
        root = self.path.parent
        base = root / "correspondence/0"
        (base / "codecs").mkdir(parents=True)
        (base / "native").mkdir()
        proof = root / "experiments/sdk-val-extraction/Proof.lean"
        proof.parent.mkdir(parents=True)
        proof.write_text("original")
        write_json(root / "Cargo.lock", {})
        write_json(base / "schema.json", native_codec.read(self.path))
        write_json(base / "codecs/report.json", dict(self.model, dependencies={}))
        write_json(base / "native/report.json", dict(pins=dict(self.pins,
            sources={str(proof.relative_to(root)): digest(proof)})))
        binding = dict(self.data, imports={}, sdk_report_sha256=digest(base / "native/report.json"))
        write_json(base / "native/bindings.json", binding)
        native = dict(status=binding["status"], statements=binding["statements"], slots=binding["slots"],
                      sha256=digest(base / "native/bindings.json"), checker={})
        strict = dict(format="srbl-correspondence-v1", endpoints={"p::flag": {}}, status="incomplete",
                      packages={"p": dict(directory="0", native_codec=native)})
        write_json(root / "correspondence/report.json", strict)
        report = dict(strict=strict, repository=dict(inventory=["p::flag"]), sha256="test",
                      config=dict(workspace=str(root), soroban_lean=str(root)),
                      artifacts={str(f.relative_to(root)): digest(f) for f in root.rglob("*.json")},
                      inputs=dict(sources={}, lock=digest(root / "Cargo.lock"), spec=None, design=None),
                      obligations=[], exit_code=3)
        self.assertEqual(inspect(root, report)["exit_code"], 3)
        proof.write_text("modified")
        self.assertEqual(inspect(root, report)["changed"], [str(proof)])
        write_json(base / "native/bindings.json", {})
        with self.assertRaisesRegex(CheckError, "changed native SDK evidence"):
            inspect(root, report)

    def test_version_gate_before_extraction(self):
        for sdk in [[], ["30.0.1"], ["30.0.0", "29.0.0"]]:
            with self.assertRaisesRegex(CheckError, "single SDK"):
                native_codec.replay(None, None, sdk, self.model)


if __name__ == "__main__":
    unittest.main()
