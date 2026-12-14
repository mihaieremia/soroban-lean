#!/usr/bin/env python3
"""Extract `rust/shim-fixtures` with the pinned Charon + Aeneas and check each fixture.

Usage (needs AENEAS_HOME, the unpacked Aeneas release; see cli/compatibility.json):
    python3 aeneas-bridge/scripts/check_shim_fixtures.py

Each fixture module exercises one soroban-sdk-aeneas-shim addition. The check passes when
Aeneas translates the crate with -abort-on-error, every fixture function reaches Funs.lean,
and each calls the shim external (or generated client method) that the addition provides.
"""
from __future__ import annotations

import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

CRATE = Path(__file__).resolve().parent.parent / "rust" / "shim-fixtures"

# fixture function -> names its Lean body must mention
EXPECTED: dict[str, list[str]] = {
    # tuple IntoVal<Env, Vec<Val>>
    "tuple_into_val.args3": ["TupleT0T1T2.Insts.Soroban_sdk_aeneas_shimIntoValEnvVecVal.into_val"],
    "tuple_into_val.args6": ["TupleT0T1T2T3T4T5.Insts.Soroban_sdk_aeneas_shimIntoValEnvVecVal.into_val"],
    "tuple_into_val.args8": ["TupleT0T1T2T3T4T5T6T7.Insts.Soroban_sdk_aeneas_shimIntoValEnvVecVal.into_val"],
    # auth module
    "auth.authorize_transfer": [
        "soroban_sdk_aeneas_shim.auth.InvokerContractAuthEntry.Contract",
        "soroban_sdk_aeneas_shim.Env.authorize_as_current_contract",
    ],
    # #[contractclient]
    "contractclient.PoolClient.supply": ["soroban_sdk_aeneas_shim.Env.invoke_contract Std.I128"],
    "contractclient.PoolClient.try_withdraw": [
        "soroban_sdk_aeneas_shim.Env.try_invoke_contract Std.I128",
        "contractclient.PoolError",
    ],
    "contractclient.PoolClient.pause": ["soroban_sdk_aeneas_shim.Vec.new"],
    "contractclient.supply_through_client": ["contractclient.PoolClient.supply"],
    "contractclient.try_withdraw_through_client": ["contractclient.PoolClient.try_withdraw"],
    "contractclient.pause_through_client": ["contractclient.PoolClient.pause"],
    # StellarAssetClient::try_trust
    "try_trust.trust_ok": ["soroban_sdk_aeneas_shim.StellarAssetClient.try_trust"],
    # Map::get_unchecked
    "map_get_unchecked.balance_of": ["soroban_sdk_aeneas_shim.Map.get_unchecked"],
    # Map::env
    "map_env.values_vec": ["soroban_sdk_aeneas_shim.Map.env"],
    # Bytes::copy_into_slice
    "bytes_copy_into_slice.to_array32": ["soroban_sdk_aeneas_shim.Bytes.copy_into_slice"],
    # PartialEq for Executable
    "executable_eq.is_stellar_asset": [
        "soroban_sdk_aeneas_shim.Executable.Insts.CoreCmpPartialEqExecutable",
    ],
}


def bodies(funs: str) -> dict[str, str]:
    """Map each top-level `def` name to its text up to the next declaration."""
    out = {}
    for block in re.split(r"\n(?=(?:@\[[^\n]*\]\n)?def )", funs):
        match = re.search(r"^def (\S+)", block, re.M)
        if match:
            out[match.group(1)] = block
    return out


def main() -> int:
    home = os.environ.get("AENEAS_HOME")
    if not home:
        print("set AENEAS_HOME to the unpacked Aeneas release", file=sys.stderr)
        return 2
    with tempfile.TemporaryDirectory() as tmp:
        llbc = Path(tmp) / "fixtures.llbc"
        lean = Path(tmp) / "lean"
        subprocess.run([f"{home}/charon", "cargo", "--preset=aeneas", "--dest-file", str(llbc)],
                       cwd=CRATE, check=True)
        subprocess.run([f"{home}/aeneas", "-backend", "lean", "-abort-on-error", "-dest", str(lean),
                        "-split-files", str(llbc)], check=True, stdout=subprocess.DEVNULL)
        defs = bodies((lean / "Funs.lean").read_text())
    failures = []
    for name, needles in EXPECTED.items():
        body = defs.get(name)
        if body is None:
            failures.append(f"{name}: not in Funs.lean")
            continue
        flat = " ".join(body.split())
        failures += [f"{name}: does not mention {n}" for n in needles if n not in flat]
    for failure in failures:
        print(failure, file=sys.stderr)
    if not failures:
        print(f"shim fixtures: {len(EXPECTED)} functions extracted with the expected externals")
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main())
