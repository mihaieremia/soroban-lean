"""Generate a total cost enum bridge from the pinned ordinary tracker initializer."""
import hashlib
import json
from pathlib import Path
import re

PIN = "0980f36242e432056d95c6b5b5d15a37c507bf60b4cf6b0978a9c2205948c477"


VM = {
    "vm.rs": "dcaa075b50bb4aa900ef1dec78a715fcdcb2e189f80d61a85cc03aa9d5676ae0",
    "vm/dispatch.rs": "6814aed8a87857b728a4a0dcffd959df516bad781875fe874ecc035e232e0eae",
    "vm/fuel_refillable.rs": "b8e65b7971534028a2e4f2e865653cee23252a4b750ba5c9da35071b7b1cb110",
}


def source_root(metadata):
    host, = [Path(p["manifest_path"]).parent for p in json.loads(metadata.read_text())["packages"]
             if p["name"] == "soroban-env-host" and p["version"] == "30.0.1"]
    return host / "src"


def verify_vm_sources(metadata):
    root = source_root(metadata)
    for name, pin in VM.items():
        if hashlib.sha256((root / name).read_bytes()).hexdigest() != pin:
            raise ValueError(f"VM assumptions require review for {name}")


def generate(metadata):
    data = (source_root(metadata) / "budget.rs").read_bytes()
    if hashlib.sha256(data).hexdigest() != PIN:
        raise ValueError("unexpected host tracker")
    block = data.decode().split("let mut init_input = || tracker.inputs = Some(0);")[1]
    block = block.split("match ct {", 1)[1].split("\n            }", 1)[0]
    rows = []
    for line in block.splitlines():
        arm = line.partition("//")[0].strip()
        if arm:
            match = re.fullmatch(r"ContractCostType::(\w+) => (init_input)?\(\),", arm)
            if not match:
                raise ValueError(arm)
            rows.append((match[1], "true" if match[2] else "false"))
    if len(dict(rows)) != len(rows) or len(rows) != 95:
        raise ValueError("incomplete host tracker")
    return """import Composition
import SorobanLean.Host.Meter
namespace LedgerRates
open srbl_host30 stellar_xdr.generated.contract_cost_type SorobanLean.Host
def entry : Meter.Cost → ContractCostType × Bool
""" + "".join(f"  | .{name} => (.{name}, {shape})\n" for name, shape in rows) + "end LedgerRates\n"
