"""Reproduce the compact import index from the pinned protocol 30 host interface."""
import argparse
import hashlib
import json
from pathlib import Path

PIN = "1d923c53304031a6d77a5f1a555f6aca75f91a123eb1f82e53f8dbf0d2efe534"
INDEX = Path(__file__).resolve().parents[2] / "cli/srbl_core/host30.json"

# These are references to decoded operations, never an ABI equivalence claim.
SPECIAL = {
    "log_from_linear_memory": "Host.Guest.logDisabled",
    "bytes_copy_from_linear_memory": "Host.MemoryAbi.copyFrom",
    "bytes_copy_to_linear_memory": "Host.MemoryAbi.copyTo",
    "string_copy_to_linear_memory": "Host.MemoryAbi.copyTo",
    "symbol_copy_to_linear_memory": "Host.MemoryAbi.copyTo",
    "bytes_new_from_linear_memory": "Host.MemoryAbi.bytesNew",
    "string_new_from_linear_memory": "Host.MemoryAbi.stringNew",
    "symbol_new_from_linear_memory": "Host.MemoryAbi.symbolNew",
    "symbol_index_in_linear_memory": "Host.MemoryAbi.symbolIndex",
    "symbol_len": "Host.SymbolCodec.symbolLen",
    "map_new_from_linear_memory": "Host.MemoryAbi.denseNew",
    "map_unpack_to_linear_memory": "Host.MemoryAbi.denseUnpack",
    "sparse_map_new_from_linear_memory": "Host.MemoryAbi.sparseNew",
    "sparse_map_unpack_to_linear_memory": "Host.MemoryAbi.sparseUnpack",
    "vec_unpack_to_linear_memory": "Host.MemoryAbi.vecUnpack",
    "vec_new_from_linear_memory": "Host.MemoryAbi.vecNew",
    "contract_event": "SDK.Invocation.publish",
    "require_auth": "SDK.Invocation.requireAuth",
    "call": "Host.Dispatch.invoke",
    "try_call": "Host.Dispatch.tryInvoke",
    "put_contract_data": "Host.StorageFrame.putContractData",
    "del_contract_data": "Host.StorageFrame.delContractData",
    "get_contract_data": "Host.StorageFrame.getContractData",
    "has_contract_data": "Host.StorageFrame.hasContractData",
    "extend_contract_data_ttl": "Host.Storage.extendContractDataTtl",
    "extend_contract_data_ttl_v2": "Host.Storage.extendContractDataTtlV2",
    "extend_current_contract_instance_and_code_ttl": "SDK.LedgerBindings.extendCurrent",
    "extend_contract_instance_and_code_ttl": "SDK.LedgerBindings.extendBoth",
    "extend_contract_instance_and_code_ttl_v2": "SDK.LedgerBindings.extendV2",
    "extend_contract_instance_ttl": "SDK.LedgerBindings.extendInstance",
    "extend_contract_code_ttl": "SDK.LedgerBindings.extendCode",
    "get_address_from_muxed_address": "Host.MuxedStrKey.Address.base",
    "get_id_from_muxed_address": "Host.MuxedStrKey.Address.id",
    "get_delegated_signers_for_current_auth_check": "SDK.AddressBindings.getDelegatedSigners",
    "prng_bytes_new": "Host.FramePrng.bytesNew",
    "prng_reseed": "Host.FramePrng.reseed",
    "prng_u64_in_inclusive_range": "Host.FramePrng.inclusive",
    "prng_vec_shuffle": "Host.FramePrng.shuffle",
    "compute_hash_sha256": "Host.Sha256.digest",
    "compute_hash_keccak256": "Host.Keccak256.digest",
    "verify_sig_ed25519": "Host.Ed25519.verifyStrict",
    "recover_key_ecdsa_secp256k1": "Host.Ecdsa.recoverSecp256k1",
    "verify_sig_ecdsa_secp256r1": "Host.Ecdsa.verifySecp256r1",
    "poseidon_permutation": "Host.Poseidon.permutation",
    "poseidon2_permutation": "Host.Poseidon.permutation2",
    "deserialize_from_bytes": "Host.ScValDecode.decode",
    "serialize_to_bytes": "Host.ScValEncode.encode",
}


def camel(name):
    head, *rest = name.split("_")
    return head + "".join(word.capitalize() for word in rest)


def crypto_reference(name):
    if name.startswith("verify_sig_ml_dsa_"):
        return "Host.MlDsa.verify" + name.rsplit("_", 1)[1]
    for prefix, curve in (("bls12_381_", "bls"), ("bn254_", "bn")):
        if not name.startswith(prefix):
            continue
        op = name[len(prefix):]
        if op.startswith("fr_"):
            return "SDK.Crypto." + name
        if op.startswith(("hash_", "map_")):
            return "Host.PointAbi." + camel(op)
        if op == "multi_pairing_check":
            return "Host.PointAbi." + curve
        if op.startswith("check_"):
            op = op.split("_")[1] + "_check"
        return "Host.PointAbi." + camel(curve + "_" + op.replace("_is_on_curve", "_on_curve"))
    return None


def reference(module, name):
    if name in SPECIAL:
        return SPECIAL[name]
    if name in ("map_put", "map_get", "map_del", "map_has", "vec_first_index_of",
                "vec_last_index_of", "vec_binary_search"):
        return "Host.CollectionAbi." + camel(name)
    if module == "crypto":
        return crypto_reference(name)
    if module == "int":
        if "256" in name:
            return ("Host.Int256Codec." if "obj_" in name or "_bytes" in name else "Host.Math.") + name
        if name.startswith("obj_") and name.endswith(("_u64", "_i64")):
            return "Host.ScalarObjects." + name
        return "Host.ScalarCodec." + name
    if name in ("obj_cmp", "fail_with_error", "string_len", "string_to_bytes", "bytes_to_string"):
        return "Host.Guest." + camel(name)
    if name in ("get_contract_id", "get_asset_contract_id", "create_executable_tag"):
        return "SDK.LedgerBindings." + camel(name)
    if module == "ledger" or name == "delegate_account_auth":
        return "SDK.LifecycleBindings." + camel(name)
    if module == "address":
        return "SDK.AddressBindings." + camel(name)
    if module == "context" and name.startswith("get_"):
        return "Host.LedgerContext." + camel(name)
    for prefix, model in (("vec_", "VectorModel"), ("map_", "MapModel"), ("bytes_", "Bytes")):
        if name.startswith(prefix) and "linear_memory" not in name:
            return f"Host.{model}." + camel(name[len(prefix):])
    return None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("interface", type=Path)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    raw = args.interface.read_bytes()
    if hashlib.sha256(raw).hexdigest() != PIN:
        parser.error("expected soroban-env-common 30.0.0 env.json")
    rows = {}
    for module in json.loads(raw)["modules"]:
        for fn in module["functions"]:
            if (module["name"] == "test" or fn.get("min_supported_protocol", 0) > 30
                    or fn.get("max_supported_protocol", 30) < 30):
                continue
            key = module["export"] + "." + fn["export"]
            rows[key] = [fn["name"], [a["type"] for a in fn["args"]], fn["return"],
                         reference(module["name"], fn["name"])]
    text = "{\n" + ",\n".join(f'  "{k}": {json.dumps(v)}' for k, v in sorted(rows.items())) + "\n}\n"
    if args.write:
        INDEX.write_text(text)
    if INDEX.read_text() != text:
        parser.error("stale host index")
    print(len(rows), "production imports,", sum(bool(row[-1]) for row in rows.values()), "model references")


if __name__ == "__main__":
    main()
