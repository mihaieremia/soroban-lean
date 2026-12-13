"""Static successful-path fuel prediction for the pinned ledger guest.

Model Wasmi's straight-line translation independently of the executing VM.
The block entry prepays all instructions. Imported calls never begin a new
block, so a successful fuel reset leaves zero consumption up to the next
boundary. Source hashes bind the assumptions, not a proof of Rust semantics.
"""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import re

GUEST = "757fc2ec5ca9b9bdb8fcead1aaa549668eec791f108c29447e3e52270bfb7368"
PINS = {
    ("soroban-env-host", "30.0.1"): {
        "budget.rs": "0980f36242e432056d95c6b5b5d15a37c507bf60b4cf6b0978a9c2205948c477",
        "budget/wasmi_helper.rs": "72c4869ce8a190b7afb82091692330700c6f43ba984164815d95ca3c1d62b6b3",
        "vm.rs": "dcaa075b50bb4aa900ef1dec78a715fcdcb2e189f80d61a85cc03aa9d5676ae0",
        "vm/dispatch.rs": "6814aed8a87857b728a4a0dcffd959df516bad781875fe874ecc035e232e0eae",
        "vm/fuel_refillable.rs": "b8e65b7971534028a2e4f2e865653cee23252a4b750ba5c9da35071b7b1cb110",
    },
    ("soroban-wasmi", "29.0.0"): {
        "engine/config.rs": "eb16cecefa228044764d5c7a2506194d5ee9db02f3a1688aa1ea282f9ed6e9fd",
        "engine/executor.rs": "d8d4ae7641ab0deceb58658870faa0f4dd5835516287bfc1a6b1f24a31360928",
        "engine/func_builder/translator.rs": "ffa5732f3137c38213608583984804ebc607a25a417993c47ea3850eb6b99211",
        "engine/func_builder/inst_builder.rs": "fa4da46fcd8f6626cc384cc98a83fd30d0f8b042be8717b25f6d2cd62fb97d6e",
        "engine/bytecode/mod.rs": "d7acd5404320a895db46253b33993b425e3429f307668233a0f0ff0f5a2aabd5",
        "store.rs": "b9016f901590b02d276b99e6c8de3f49ccc5c35b8b151e8c761bac3d673a8051",
    },
    ("wasmi_core", "0.13.0"): {
        "untyped.rs": "991480db448bd06a14206d63b80cf9941205e8fd85cf9a4bbf63469eafc05c7a",
    },
}


def sources(metadata):
    packets = json.loads(metadata.read_text())["packages"]
    hashes, files = {}, {}
    for (name, version), paths in PINS.items():
        package, = [p for p in packets if p["name"] == name and p["version"] == version]
        if package["source"] != "registry+https://github.com/rust-lang/crates.io-index":
            raise ValueError(f"unrecognized source for {name}")
        root = Path(package["manifest_path"]).parent / "src"
        for path, digest in paths.items():
            key = f"{name}-{version}/src/{path}"
            data = (root / path).read_bytes()
            if sha256(data).hexdigest() != digest:
                raise ValueError(f"fuel assumptions changed in {key}")
            hashes[key] = digest
            files[path] = data.decode()
    return hashes, files


# Visitor names in engine/func_builder/translator.rs. The pinned guest has
# a single () -> i64 function with imports x.3 and x.8 and no start function.
VISITORS = {
    0x10: "call", 0x1B: "select", 0x20: "local_get", 0x21: "local_set",
    0x22: "local_tee", 0x41: "i32_const", 0x42: "i64_const", 0x4B: "i32_gt_u",
    0x6B: "i32_sub", 0x84: "i64_or", 0x86: "i64_shl", 0x88: "i64_shr_u",
    0xA7: "i32_wrap_i64", 0xAD: "i64_extend_i32_u",
}


def decode(data):
    if sha256(data).hexdigest() != GUEST:
        raise ValueError("unexpected ledger guest")
    # Section id, payload length, function count, body size, local groups.
    if data[78:87] != bytes.fromhex("0a 34 01 32 02 01 7e 02 7f") or data[131] != 0x0B:
        raise ValueError("unexpected ledger body layout")
    locals_count = data[83] + data[85]
    ops, imports = [], []
    pos = 87
    while pos < 131:
        op = data[pos]
        pos += 1
        if op not in VISITORS:
            raise ValueError(f"unsupported instruction {op:#x}")
        ops.append(VISITORS[op])
        if op == 0x10:
            # rustc emits a padded five-byte index for each direct call.
            if data[pos:pos+5] not in (b"\x80\x80\x80\x80\0", b"\x81\x80\x80\x80\0"):
                raise ValueError("unexpected call index")
            imports.append(("x.3", "x.8")[data[pos] & 1])
            pos += 5
        elif op in (0x20, 0x21, 0x22, 0x41, 0x42):
            if data[pos] >= 64:
                raise ValueError("expected nonnegative single-byte immediate")
            pos += 1
    if pos != 131 or imports != ["x.3", "x.8"]:
        raise ValueError("wrong fuel boundaries")
    return locals_count, ops, imports


def prices(files):
    helper = files["budget/wasmi_helper.rs"]
    base, = re.findall(r"fuel_costs\.base = (\d+);", helper)
    call, = re.findall(r"fuel_costs\.call = (\d+);", helper)
    memory, = re.findall(r"let memory_bytes_per_fuel = (\d+);", files["engine/config.rs"])
    # Wasmi's UntypedValue is repr(transparent) over u64. Both locals and
    # kept registers are billed in complete groups, using integer division.
    return dict(base=int(base), call=int(call), registers_per_fuel=int(memory) // 8)


def predict(metadata: Path, wasm: Path) -> dict:
    hashes, files = sources(metadata)
    costs = prices(files)
    locals_count, ops, imports = decode(wasm.read_bytes())
    # init_func_body_block emits one ConsumeFuel. Each visit_call contributes
    # the calibrated call rate only. visit_end invokes visit_return, which
    # drops the frame's locals while keeping its one i64 result.
    breakdown = dict(entry=costs["base"], locals=locals_count // costs["registers_per_fuel"],
                     operators=(len(ops) - len(imports)) * costs["base"],
                     calls=len(imports) * costs["call"], implicit_return=costs["base"],
                     drop_keep=1 // costs["registers_per_fuel"] if locals_count else 0)
    return dict(status="predicted_under_assumptions", wasm_sha256=GUEST, sources=hashes,
                fuel=[sum(breakdown.values())] + [0] * len(imports), imports=imports,
                prices=costs, locals=locals_count, opcodes=ops, breakdown=breakdown,
                assumptions=["The pinned Wasmi translator and executor implement the modeled block costs.",
                             "Successful instantiation, dispatch, both imports and sufficient initial fuel.",
                             "Host calibration is active and fuel counters reset at each import."])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--metadata", required=True, type=Path)
    parser.add_argument("--wasm", required=True, type=Path)
    args = parser.parse_args()
    print(json.dumps(predict(args.metadata, args.wasm), indent=2, sort_keys=True))
