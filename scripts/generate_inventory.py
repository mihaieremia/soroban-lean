#!/usr/bin/env python3
"""Create the Protocol 30 guest surface inventory from the pinned upstream inputs."""

import argparse
import hashlib
import json
from pathlib import Path
import re


HOST_REV = "6e6c4a87f46c7fdab0c2e2be82901b1e32378223"
WASMI_VERSION = "0.31.1-soroban.29.0.0"
WASMPARSER_VERSION = "0.116.1"
HOST_ROOT = f"https://github.com/stellar/rs-soroban-env/blob/{HOST_REV}"
OPERATOR = re.compile(r"^\s*@(\w+)\s+(\w+)\b.*=>\s+(visit_\w+)", re.MULTILINE)


def read_source(path):
    data = path.read_bytes()
    return data.decode("utf-8"), hashlib.sha256(data).hexdigest()


def host_imports(source):
    for module in json.loads(source)["modules"]:
        for function in module["functions"]:
            minimum = function.get("min_supported_protocol")
            maximum = function.get("max_supported_protocol")
            yield {
                "id": f"host:{function['name']}",
                "module": module["name"],
                "import": [module["export"], function["export"]],
                "parameters": [arg["type"] for arg in function["args"]],
                "result": function["return"],
                "min_protocol": minimum,
                "max_protocol": maximum,
                "eligible": (minimum is None or minimum <= 30)
                and (maximum is None or maximum >= 30),
            }


def wasm_instructions(source):
    operators = OPERATOR.findall(source)
    if not operators:
        raise ValueError("no Wasm operators found in wasmparser's for_each_operator")
    for proposal, operator, _visitor in operators:
        # Float operators are grouped in MVP as well as the disabled float proposals.
        if proposal in {"mvp", "bulk_memory", "sign_extension"} and not re.search(
            r"F(?:32|64)", operator
        ):
            yield {"id": f"wasm:{operator}", "proposal": proposal, "eligible": True}


def build_inventory(env_json, wasmparser, frame, sac):
    env, env_sha = read_source(env_json)
    wasm, wasm_sha = read_source(wasmparser)
    frame_source, frame_sha = read_source(frame)
    sac_source, sac_sha = read_source(sac)
    dispatcher = frame_source.split("fn invoke_function_and_return_val", 1)[1].split(
        "pub fn invoke_function", 1
    )[0]
    asset_contract = sac_source.split("impl StellarAssetContract", 1)[1]
    entrypoints = re.findall(
        r"^\s+HostFunction::(\w+)\(.*=>", dispatcher, re.MULTILINE
    )
    handlers = re.findall(
        r"^\s+pub\(crate\) fn (\w+)\(", asset_contract, re.MULTILINE
    )
    if not entrypoints or not handlers:
        raise ValueError("could not recover native host or asset-contract handlers")

    return {
        "protocol": 30,
        "host_revision": HOST_REV,
        "wasmi": WASMI_VERSION,
        "wasmparser": WASMPARSER_VERSION,
        "sources": {
            "host_imports": {
                "url": f"{HOST_ROOT}/soroban-env-common/env.json",
                "sha256": env_sha,
            },
            "wasm_operators": {
                "url": f"https://docs.rs/crate/wasmparser/{WASMPARSER_VERSION}/source/src/lib.rs",
                "sha256": wasm_sha,
            },
            "wasm_profile": (
                f"{HOST_ROOT}/soroban-env-host/src/budget/wasmi_helper.rs"
            ),
            "top_level": {
                "url": f"{HOST_ROOT}/soroban-env-host/src/host/frame.rs",
                "sha256": frame_sha,
            },
            "stellar_asset_contract": {
                "url": f"{HOST_ROOT}/soroban-env-host/src/builtin_contracts/"
                "stellar_asset_contract/contract.rs",
                "sha256": sac_sha,
            },
        },
        "targets": [
            *host_imports(env),
            *({"id": f"entry:{name}", "eligible": True} for name in entrypoints),
            *({"id": f"sac:{name}", "eligible": True} for name in handlers),
            *wasm_instructions(wasm),
        ],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for source in ("env-json", "wasmparser", "frame", "sac"):
        parser.add_argument(f"--{source}", type=Path, required=True)
    args = parser.parse_args()
    inventory = build_inventory(args.env_json, args.wasmparser, args.frame, args.sac)
    targets = inventory.pop("targets")
    metadata = json.dumps(inventory, indent=2)
    rows = ",\n".join(f"    {json.dumps(target)}" for target in targets)
    print(f'{metadata[:-2]},\n  "targets": [\n{rows}\n  ]\n}}')


if __name__ == "__main__":
    main()
