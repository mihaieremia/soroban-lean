#!/usr/bin/env python3
"""Observe exact x/2 Wasm execution and final settlement in the pinned Soroban VM."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess

from test_native_linker_x2 import HOST_SOURCES, ROOT, VM, digest, packages, pinned_source
from test_native_refcell_effects import RUST_TOOLCHAIN
from test_native_wasmi_fuel import HOST_FUEL_CONFIG_SHA256, X2_FIXTURE_SHA256


EXAMPLE = ROOT / "examples/native-dispatch-x2-vm-probe"
BUDGET = "soroban-env-host/src/budget.rs"
SOURCES = {
    **HOST_SOURCES,
    BUDGET: "2ce3d7ba5c0c1ad1593a4e76c2ab1b7d88d5aede0501e875dd99902f8346fe80",
    "soroban-env-host/src/budget/dimension.rs": "14d8a99a08a0844636e62d66a77e15d9a215929a65bc062777730f88ce532bfe",
    "soroban-env-host/src/events/diagnostic.rs": "a66118d5747c50c89b1c7e1fa859b6b43b91f10add59353f274b115e3a171776",
    "soroban-env-host/src/host.rs": "29dab11703256fe8fa58cf1f76556540325a8ca55beec6f75b75539d0d74f44e",
    "soroban-env-host/src/host/metered_clone.rs": "e987eab2736380414d73d6d353743c42410751fac027630a9172fd6e812c1469",
    "soroban-env-host/src/host_object.rs": "f48df34cfd08f6a06c2b6a7e34e227524832648db1999792ff3f656d308e916e",
    "soroban-env-host/src/vm/fuel_refillable.rs": "b8e65b7971534028a2e4f2e865653cee23252a4b750ba5c9da35071b7b1cb110",
    "soroban-env-common/src/error.rs": "efd9f516f411d55dd01a22e33f3418068d82c715290382e98a5cba4f58bdc46e",
    "soroban-env-common/src/symbol.rs": "8c11e956065de27f8d67d55eab1fdfacc515d31c57c3e8e30baa5d905d30d68d",
}
BLOCK_FUEL = 69
RETURN_WORD = "0x0000001e00000004"
BUDGET_ERROR_WORD = "0x0000000500000703"


def fixture(prefix, inventory):
    report = prefix / "native-dispatch-x2.json"
    data = json.loads(report.read_bytes())
    artifact = data["artifact"]
    checked = data["ledger_version_prefix"]
    wasm = prefix / "contract.wasm"
    if (data["host_revision"] != inventory["host_revision"] or data["protocol"] != inventory["protocol"] or
            artifact["wasm_file"] != "contract.wasm" or
            any(sha != X2_FIXTURE_SHA256 for sha in (artifact["sha256"], checked["artifact_sha256"], digest(wasm))) or
            checked["host_fuel_config_sha256"] != HOST_FUEL_CONFIG_SHA256 or
            checked["observed_instructions"] != [["ConsumeFuel", BLOCK_FUEL], ["Call", 0], ["Return", 0, 1]]):
        raise ValueError("expected the pinned x/2 Wasm and its checked Soroban Wasmi instruction prefix")
    return report, wasm


def native_runner(args, inventory, output, wasm):
    source = output / "source"
    lock, binding = pinned_source(args, inventory, source)
    for path, expected in SOURCES.items():
        if digest(source / path) != expected:
            raise ValueError(f"unexpected pinned source at {path}")
    additions = {VM: "probe.rs", BUDGET: "budget.rs"}
    for path, name in additions.items():
        with (source / path).open("ab") as rust:
            rust.write(b"\n\n" + (EXAMPLE / name).read_bytes())
    runtime = output / "runtime"
    (runtime / "src").mkdir(parents=True)
    (runtime / "Cargo.toml").write_text(
        '[package]\nname = "native_x2_vm_execution"\nversion = "0.0.0"\nedition = "2021"\n\n'
        '[dependencies]\nsoroban-env-host = { path = "../source/soroban-env-host" }\n'
    )
    (runtime / "src/main.rs").write_text(
        'fn main() -> Result<(), Box<dyn std::error::Error>> {\n'
        '    let fixture = std::env::args_os().nth(1).expect("Wasm fixture path");\n'
        '    let bytes = std::fs::read(fixture)?;\n'
        '    soroban_env_host::vm::native_x2_vm_execution_probe(&bytes)?;\n'
        '    Ok(())\n}\n'
    )
    (runtime / "Cargo.lock").write_bytes(lock)
    env = {**os.environ, "RUSTUP_TOOLCHAIN": RUST_TOOLCHAIN, "GIT_REVISION": inventory["host_revision"]}
    with (output / "runtime.log").open("w") as log:
        subprocess.run(["cargo", "build"], cwd=runtime, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        resolved = {item for item in packages((runtime / "Cargo.lock").read_text()) if item[0] != "native_x2_vm_execution"}
        if not resolved <= packages(lock.decode()):
            raise ValueError("the native x/2 invocation probe resolved a package outside the pinned lock")
        execution = subprocess.run(["cargo", "run", "--locked", "--", wasm], cwd=runtime, env=env,
                                   stdout=subprocess.PIPE, stderr=log, text=True, check=True)
    observations = output / "native-observations.txt"
    observations.write_text(execution.stdout)
    return observations, {
        "host_lock_sha256": digest(source / "Cargo.lock"), "runtime_lock_sha256": digest(runtime / "Cargo.lock"),
        "host_import": binding, "probe_sources_sha256": {name: digest(EXAMPLE / name) for name in additions.values()},
        "observations_sha256": digest(observations),
    }


def check_observations(path):
    rows = {}
    for line in path.read_text().splitlines():
        label, *fields = line.split()
        if label in rows:
            raise ValueError(f"duplicate native observation: {label}")
        rows[label] = {key: int(value) if value.isdecimal() else value
                       for key, value in (field.split("=", 1) for field in fields)}
    if rows.keys() != {"calibration", "success", "short", "raw_short"}:
        raise ValueError("expected calibration, both native invocation outcomes, and the raw Wasmi trap")
    setup = rows["calibration"]
    overhead, calls, rate = (setup[name] for name in ("overhead_cpu", "overhead_calls", "cpu_per_fuel"))
    if not isinstance(overhead, int) or overhead <= 0 or calls != 4 or rate != 4:
        raise ValueError("unexpected pinned native invocation cost calibration")
    for label, entry, word, iterations, dispatches, extra_calls in (
        ("success", 1000, RETURN_WORD, BLOCK_FUEL, 1, 3),
        ("short", BLOCK_FUEL - 1, BUDGET_ERROR_WORD, 0, 0, 1),
    ):
        row = rows[label]
        dispatch_cpu = 295 * dispatches
        cpu = overhead + iterations * rate + dispatch_cpu
        limit = overhead + entry * rate
        expected = {
            "cpu_limit": limit, "entry_fuel": entry, "word": word, "wasm_iterations": iterations,
            "wasm_cpu": iterations * rate, "dispatches": dispatches, "dispatch_cpu": dispatch_cpu,
            "invocations": 1, "meter_calls": calls + extra_calls, "cpu_consumed": cpu,
            "cpu_remaining": limit - cpu, "final_fuel_consumed": 0, "final_fuel_total": 0,
        }
        if row != expected:
            raise ValueError(f"unexpected pinned native invocation outcome for {label}: {row}")
    if rows["raw_short"] != {"trap": "OutOfFuel", "fuel_consumed": 0, "fuel_total": BLOCK_FUEL - 1}:
        raise ValueError("the raw Wasmi short-fuel call did not fail at its first block charge")
    return rows


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_bytes())
    prefix_report, wasm = fixture(args.prefix.resolve(), inventory)
    output.mkdir(parents=True, exist_ok=True)
    artifact = output / "contract.wasm"
    shutil.copyfile(wasm, artifact)
    observations, metadata = native_runner(args, inventory, output, artifact)
    observed = check_observations(observations)
    report = output / "native-x2-vm-execution.json"
    report.write_text(json.dumps({
        "scope": "pinned-Soroban-Vm-invoke_function_raw-fixture-observations",
        "protocol": inventory["protocol"], "host_revision": inventory["host_revision"],
        "rust_toolchain": RUST_TOOLCHAIN, "host_sources_sha256": SOURCES,
        "compiled_prefix_report_sha256": digest(prefix_report),
        "artifact": {"file": artifact.name, "sha256": X2_FIXTURE_SHA256, "first_block_fuel": BLOCK_FUEL},
        "native_probe": {**metadata, "observations": observed},
        "boundaries": [
            "Diagnostic level is disabled. CPU uses the host's default cost schedule for the native fixture.",
            "CPU limits are set after instantiation. Each case checks the fuel quote after an independent overhead calibration.",
            "The harness appends CPU limit setup and counter readers to the archived source and calls its original VM path.",
            "The separate raw Wasmi check confirms OutOfFuel before settlement. The Soroban invocation resets the store and returns Budget/ExceededLimit.",
        ],
    }, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for argument in ("host", "engine", "prefix", "output"):
        parser.add_argument(f"--{argument}", type=Path, required=True)
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native x/2 VM execution audit failed: {error}\n")
