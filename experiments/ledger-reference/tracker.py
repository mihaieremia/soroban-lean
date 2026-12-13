"""Generate a total cost enum bridge from the pinned ordinary tracker initializer."""
import hashlib
import json
from pathlib import Path
import re

PIN = "0980f36242e432056d95c6b5b5d15a37c507bf60b4cf6b0978a9c2205948c477"


def generate(metadata):
    host, = [Path(p["manifest_path"]).parent for p in json.loads(metadata.read_text())["packages"]
             if p["name"] == "soroban-env-host" and p["version"] == "30.0.1"]
    data = (host / "src/budget.rs").read_bytes()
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
