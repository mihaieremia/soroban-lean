"""Reproduce the compact import index from the pinned protocol 30 host interface."""
import argparse
import hashlib
import json
from pathlib import Path

PIN = "1d923c53304031a6d77a5f1a555f6aca75f91a123eb1f82e53f8dbf0d2efe534"
INDEX = Path(__file__).resolve().parents[2] / "cli/srbl_core/host30.json"

# These are references to decoded operations, never an ABI equivalence claim.
SPECIAL = {
    "vec_new_from_linear_memory": "Host.LinearMemory.vecNew",
    "contract_event": "SDK.Invocation.publish",
    "require_auth": "SDK.Invocation.requireAuth",
    "call": "SDK.Invocation.invoke",
    "try_call": "SDK.Invocation.tryInvoke",
    "put_contract_data": "Host.LedgerState.putContractData",
    "del_contract_data": "Host.LedgerState.delContractData",
    "get_contract_data": "Host.Storage.getContractData",
    "has_contract_data": "Host.Storage.hasContractData",
    "extend_contract_data_ttl": "Host.Storage.extendContractDataTtl",
    "extend_contract_data_ttl_v2": "Host.Storage.extendContractDataTtlV2",
    "compute_hash_sha256": "Host.Sha256.digest",
    "compute_hash_keccak256": "Host.Keccak256.digest",
    "verify_sig_ed25519": "Host.Ed25519.verifyStrict",
    "serialize_to_bytes": "Host.ScValEncode.encode",
}


def camel(name):
    head, *rest = name.split("_")
    return head + "".join(word.capitalize() for word in rest)


def reference(module, name):
    if name in SPECIAL:
        return SPECIAL[name]
    if module == "int" and "256" in name:
        return ("Host.Int256Codec." if "obj_" in name or "_bytes" in name else "Host.Math.") + name
    if module == "context" and name.startswith("get_"):
        return "Host.LedgerContext." + camel(name)
    for prefix, model in (("vec_", "VectorModel"), ("map_", "MapModel"), ("bytes_", "Bytes")):
        if name.startswith(prefix) and "linear_memory" not in name and name != "bytes_to_string":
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
