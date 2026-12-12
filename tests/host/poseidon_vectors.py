"""Replay the four width-three host vectors after building SorobanLean.Host.Poseidon."""

import hashlib
import os
from pathlib import Path
import re
import subprocess


PINS = {
    "poseidon.rs": "5875c1b96951b571a0138ec084ad3c4235db448e0d5583cce2f9ddcb2acba290",
    "poseidon_instance_bn254.rs": "550f2517cc7e439c590b2fda0ec9646bcf3096a92e9df17a8aedecd5fe5d7ee9",
    "poseidon_instance_bls12.rs": "a6eb658950ce11abd548d5fcec8a090c4e9b20b55d0ee90a50d8a01761ee0b30",
    "poseidon2.rs": "3d23c5aab91f746836dc6c3452fb5f5176882b2339506013bb6caaf430e61a01",
    "poseidon2_instance_bn254.rs": "e282c65a05bfe60219b2dd31b94288be863f0d7dbb9628c3921c5513e5e6703a",
    "poseidon2_instance_bls12.rs": "68280a5e60219a862ddb8fc103ba4da04d246b3d5a3225faa0ccb6968f66c8d9",
}


def pinned(name):
    cargo = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo"))
    for path in cargo.glob(f"registry/src/*/soroban-env-host-30.0.1/src/test/poseidon/{name}"):
        data = path.read_bytes()
        if hashlib.sha256(data).hexdigest() == PINS[name]:
            return data.decode()
    raise SystemExit(f"Missing pinned {name} in local Cargo registry")


def vector(source, marker, rows=None):
    body = source.split(marker, 1)[1].split(";", 1)[0]
    values = re.findall(r'from_hex\("(0x[0-9a-fA-F]+)"\)', body)
    if len(values) != 3 * (rows or 1):
        raise ValueError(f"Unexpected number of elements for {marker}")
    if rows:
        values = ["#[" + ",".join(values[i:i+3]) + "]" for i in range(0, len(values), 3)]
    return "#[" + ",".join(values) + "]"


def main():
    checks = ["import SorobanLean.Host.Poseidon", "open SorobanLean.Host.Poseidon"]
    for variant in ("", "2"):
        name = f"poseidon{variant}"
        tests = pinned(f"{name}.rs")
        for field in ("bn254", "bls12_381"):
            params = pinned(f"{name}_instance_{field.split('_')[0]}.rs")
            matrix = (vector(params, "static ref MAT_DIAG3_M_1:") if variant
                      else vector(params, "static ref MDS3:", 3))
            rounds = vector(params, "static ref RC3:", 64)
            case = tests.split(f"fn test_{name}_{field}_hostfn_success()", 1)[1]
            expected = vector(case, "let expected: Vec")
            checks.append(f"#guard permutation{variant} .{field} #[0,1,2] 3 5 8 56 "
                          f"{matrix} {rounds} == some {expected}")
    subprocess.run(["lake", "env", "lean", "--stdin"], input="\n".join(checks),
                   text=True, check=True)
    print("Matched all four host 30.0.1 Poseidon and Poseidon2 width-three vectors")


if __name__ == "__main__":
    main()
