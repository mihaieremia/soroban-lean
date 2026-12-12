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
        self.assertEqual(data["model_references"], 200)
        self.assertEqual(data["correspondence"], "open")
        self.assertEqual({row["status"] for row in data["imports"]}, {"model_reference"})
        self.assertEqual(bindings(data).count("\nabbrev "), 200)
        self.assertEqual(len({r["name"] for r in data["imports"]}), 200)
        self.assertFalse(any(r["module"] == "t" for r in data["imports"]))

    def test_decoded_models(self):
        refs = {row["name"]: row["lean"] for row in report()["imports"]}
        for name, target in {
            "create_contract_with_constructor": "SDK.LifecycleBindings.createContractWithConstructor",
            "extend_contract_instance_and_code_ttl_v2": "SDK.LedgerBindings.extendV2",
            "get_address_from_muxed_address": "Host.MuxedStrKey.Address.base",
            "require_auth_for_args": "SDK.AddressBindings.requireAuthForArgs",
            "obj_to_i64": "Host.ScalarObjects.obj_to_i64",
            "timepoint_obj_to_u64": "Host.ScalarCodec.timepoint_obj_to_u64",
            "sparse_map_new_from_linear_memory": "Host.Guest.sparseNew",
            "deserialize_from_bytes": "Host.ScValDecode.decode",
            "prng_vec_shuffle": "Host.Prng.shuffle",
            "verify_sig_ml_dsa_65": "Host.MlDsa.verify65",
            "bls12_381_check_g2_is_in_subgroup": "Host.CurveGroup.blsG2Check",
            "bls12_381_map_fp2_to_g2": "Host.HashToCurve.mapFp2ToG2",
            "bn254_g1_is_on_curve": "Host.CurveGroup.bnG1OnCurve",
            "bn254_multi_pairing_check": "Host.Pairing.bn",
            "poseidon2_permutation": "Host.Poseidon.permutation2",
        }.items():
            with self.subTest(name=name):
                self.assertEqual(refs[name], "SorobanLean." + target)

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
