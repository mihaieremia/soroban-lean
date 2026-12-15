"""Model candidates must remain separate from host correspondence."""
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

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
        self.assertEqual(data["coverage"]["signature_matches"], 0)
        self.assertEqual({row["signature_status"] for row in data["imports"]}, {"not_checked"})
        for field, total in data["coverage"].items():
            self.assertEqual(total, sum(module[field] for module in data["module_coverage"].values()))
        used = {key for row in data["imports"] for key in row["limitations"]}
        self.assertEqual(set(data["limitation_details"]), used)
        self.assertFalse(any("wasm_signature" in row for row in data["imports"]))

    def test_scopes(self):
        data = report()
        rows = {r["name"]: r for r in data["imports"]}
        self.assertEqual(rows["bytes_len"]["scope"], "decoded_operation")
        for row in rows.values():
            self.assertTrue({"guest_abi", "metering"}.issubset(row["limitations"]))
        for name, limitation in {
            "log_from_linear_memory": "diagnostics_disabled",
            "create_contract": "dispatch",
            "upload_wasm": "wasm_validation",
            "sparse_map_unpack_to_linear_memory": "symbol_keys",
            "prng_vec_shuffle": "sampling_fuel",
            "verify_sig_ml_dsa_87": "sampling_fuel",
            "bn254_multi_pairing_check": "pairing",
            "poseidon2_permutation": "permutation",
        }.items():
            with self.subTest(name=name):
                self.assertEqual(rows[name]["scope"], "projection")
                self.assertIn(limitation, rows[name]["limitations"])
        for name in ("vec_binary_search", "vec_new_from_linear_memory", "bn254_g1_is_on_curve"):
            self.assertEqual(rows[name]["scope"], "decoded_operation")
        self.assertEqual(bindings(data).count("_admit (f :"), 200)
        self.assertEqual(bindings(data).count("_export (f :"), 200)
        self.assertNotIn("sampling_fuel", rows["prng_bytes_new"]["limitations"])
        self.assertNotIn("dispatch", rows["update_current_contract_wasm"]["limitations"])
        self.assertNotIn("memory", rows["log_from_linear_memory"]["limitations"])

    def test_decoded_models(self):
        refs = {row["name"]: row["lean"] for row in report()["imports"]}
        for name, target in {
            "create_contract_with_constructor": "SDK.LifecycleBindings.createContractWithConstructor",
            "extend_contract_instance_and_code_ttl_v2": "SDK.LedgerBindings.extendV2",
            "get_address_from_muxed_address": "Host.MuxedStrKey.Address.base",
            "require_auth_for_args": "SDK.AddressBindings.requireAuthForArgs",
            "obj_to_i64": "Host.ScalarObjects.obj_to_i64",
            "timepoint_obj_to_u64": "Host.ScalarCodec.timepoint_obj_to_u64",
            "sparse_map_new_from_linear_memory": "Host.MemoryAbi.sparseNew",
            "deserialize_from_bytes": "Host.ScValDecode.decode",
            "prng_vec_shuffle": "Host.FramePrng.shuffle",
            "get_contract_data": "Host.StorageFrame.getContractData",
            "put_contract_data": "Host.StorageFrame.putContractData",
            "verify_sig_ml_dsa_65": "Host.MlDsa.verify65",
            "bls12_381_check_g2_is_in_subgroup": "Host.PointAbi.blsG2Check",
            "bls12_381_map_fp2_to_g2": "Host.PointAbi.mapFp2ToG2",
            "bn254_g1_is_on_curve": "Host.PointAbi.bnG1OnCurve",
            "bn254_multi_pairing_check": "Host.PointAbi.bn",
            "poseidon2_permutation": "Host.Poseidon.permutation2",
        }.items():
            with self.subTest(name=name):
                self.assertEqual(refs[name], "SorobanLean." + target)

    def test_reference(self):
        data = self.inspect(module())
        self.assertEqual(data["correspondence"], "open")
        self.assertEqual(data["imports"][0]["name"], "require_auth")
        self.assertEqual(data["imports"][0]["signature_status"], "matched")
        self.assertIn("abbrev require_auth := @SorobanLean.SDK.Invocation.requireAuth", bindings(data))

    def test_mixed_imports(self):
        # Five declarations, including two identical imports and a wrong result type.
        types = b"\x02\x60\x01\x7e\x01\x7e\x60\x01\x7e\x01\x7f"
        entries = b"\x05" + b"".join(b"\x01" + name + b"\x010\x00" + bytes([index]) for name, index in
                                    [(b"a", 0), (b"a", 0), (b"a", 1), (b"z", 0), (b"i", 0)])
        data = self.inspect(b"\0asm\1\0\0\0\x01" + bytes([len(types)]) + types
                            + b"\x02" + bytes([len(entries)]) + entries)
        self.assertEqual(data["coverage"], dict(imports=5, model_references=3, signature_matches=3,
                                               signature_mismatches=1, unknown=1, unmapped=0, projections=2))
        self.assertEqual(data["module_coverage"]["a"]["imports"], 3)
        self.assertEqual(data["module_coverage"]["a"]["signature_matches"], 2)
        self.assertEqual(data["module_coverage"]["z"]["unknown"], 1)
        self.assertEqual(data["imports"][2]["wasm_signature"], dict(params=["i64"], results=["i32"]))
        self.assertEqual(data["imports"][2]["signature_status"], "mismatched")
        self.assertEqual(data["imports"][3]["signature_status"], "unknown")
        self.assertEqual(bindings(data).count("\nabbrev "), 2)

    def test_unmapped_signature_and_empty_module(self):
        with patch("srbl_core.host.json.loads", return_value={"a.0": ["demo", ["Val"], "Void", None]}):
            data = self.inspect(module())
        self.assertEqual(data["coverage"]["signature_matches"], 1)
        self.assertEqual(data["coverage"]["unmapped"], 1)
        self.assertEqual(data["model_references"], 0)
        self.assertEqual(data["imports"][0]["scope"], "unavailable")
        self.assertNotIn("abbrev", bindings(data))
        empty = self.inspect(b"\0asm\1\0\0\0")
        self.assertFalse(any(empty["coverage"].values()))
        self.assertEqual(empty["module_coverage"], {})
        self.assertEqual(empty["correspondence"], "open")

    def test_unknown_and_mismatched(self):
        for raw, status in ((module(b"\x7f"), "signature_mismatch"), (module(name=b"z"), "unknown")):
            data = self.inspect(raw)
            self.assertEqual(data["imports"][0]["status"], status)
            self.assertEqual(data["imports"][0]["scope"], "unavailable")
            self.assertEqual(data["imports"][0]["limitations"], [status])
            self.assertEqual(data["coverage"]["signature_matches"], 0)
            self.assertNotIn("abbrev", bindings(data))

    def test_invalid(self):
        for raw in (module()[:-1], module(kind=2), b"bad", module() + b"\1\0"):
            with self.assertRaises(CheckError):
                self.inspect(raw)
