#!/usr/bin/env python3
"""Audit the pinned dispatcher charge, host forwarding, and Wasmi trap projection."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import tomllib

from test_native_budget import (
    ENTRY as BUDGET_SOURCE, PROTOCOL_28_SOURCE_HASHES as BUDGET_28_SOURCES,
    SOURCE_HASHES as BUDGET_30_SOURCES, digest,
)
from test_native_refcell_effects import check as check_refcell


ROOT = Path(__file__).resolve().parents[1]
DISPATCH = "soroban-env-host/src/vm/dispatch.rs"
SOURCES = {
    DISPATCH: "6814aed8a87857b728a4a0dcffd959df516bad781875fe874ecc035e232e0eae",
    "soroban-env-host/src/host.rs": "29dab11703256fe8fa58cf1f76556540325a8ca55beec6f75b75539d0d74f44e",
    BUDGET_SOURCE: BUDGET_30_SOURCES[BUDGET_SOURCE],
}
WASMI_CORE = {
    "name": "wasmi_core",
    "version": "0.13.0",
    "checksum": "dcf1a7db34bff95b85c261002720c00c3a6168256dcb93041d3fa2054d19856a",
}
PROTOCOL_28_SOURCES = {
    **SOURCES,
    "soroban-env-host/src/host.rs": "c1ea964df761be15b32de4842809df069209b4190cb6d53871cc47afed1ddd3c",
    BUDGET_SOURCE: BUDGET_28_SOURCES[BUDGET_SOURCE],
}
PROTOCOL_28_WASMI_CORE = {
    "name": WASMI_CORE["name"],
    "version": WASMI_CORE["version"],
    "source": (
        "git+https://github.com/stellar/wasmi?rev=0ed3f3dee30dc41ebe21972399e0a73a41944aa0"
        "#0ed3f3dee30dc41ebe21972399e0a73a41944aa0"
    ),
}
EXPRESSION = b"host.charge_budget(ContractCostType::DispatchHostFunction, None)?;"
OPAQUE = ("crate::host::error::DebugInfo", "crate::host::metered_clone", "crate::host::HostImpl",
          "crate::events")
INCLUDE = ("crate::events::diagnostic::DiagnosticLevel", "wasmi_core::trap")
HOST = "// Full name: soroban_env_host::host::{Host}::charge_budget\n"
BUDGET = "\npub fn soroban_env_host::budget::{Budget}::charge<"
ENTRY = "// Full name: soroban_env_host::vm::dispatch::native_dispatch_charge\n"
REVIEWED = {
    HOST: "8715e1e3835063447c9001c0b1a52e60e9e025c8535d42c050eedef88f4a4de5",
    BUDGET: "6fe81e7f6166f4df07bad1226036b71ffdcd5bf43ee0eab349afc21108a7d151",
    ENTRY: "909ad61d4cdb30b805401236b9ccb8c50ff54179fb0cd689b3da92921d3fb222",
    "// Full name: wasmi_core::trap::{impl From<E> for Trap}::from\n":
        "b43188d22335e691692a419bebd3eb42d2f42fcfd597d755dbb09a4bd9711097",
    "// Full name: wasmi_core::trap::{Trap}::with_reason\n":
        "ee2afa65ca69d6281d538f7780eecc30be02bb4c88127d6219998180f33b5e1c",
}
THEOREMS = [
    f"NativeBudget.DispatchCharge.{name}"
    for name in ("matches_native_outer_result", "contention_skips_charge",
                 "matches_modeled_charge", "matches_modeled_normal_charge")
]


def archive(host, revision, source, sources, wasmi_core):
    source.mkdir(parents=True)
    with tempfile.TemporaryFile() as data:
        subprocess.run(["git", "-C", host, "archive", "--format=tar", revision], stdout=data, check=True)
        data.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", source], stdin=data, check=True)
    for file, expected in sources.items():
        if digest((source / file).read_bytes()) != expected:
            raise ValueError(f"unexpected pinned host source: {file}")
    lock = (source / "Cargo.lock").read_text()
    if not any(all(pkg.get(key) == value for key, value in wasmi_core.items())
               for pkg in tomllib.loads(lock)["package"]):
        raise ValueError("the pinned Wasmi Core Trap crate was absent from the lockfile")
    dispatch = source / DISPATCH
    data = dispatch.read_bytes()
    if data.count(EXPRESSION) != 1:
        raise ValueError("expected the one pinned dispatcher charge expression")
    entry = b"\n#[allow(dead_code)]\npub(crate) fn native_dispatch_charge(host: &Host) -> Result<(), Trap> {\n"
    dispatch.write_bytes(data + entry + b"    " + EXPRESSION + b"\n    Ok(())\n}\n")
    return digest(dispatch.read_bytes())


def reviewed_bodies(pretty):
    verified = {}
    for marker, sha in REVIEWED.items():
        _, _, text = pretty.partition(marker)
        body, closing, _ = text.partition("\n}\n")
        if pretty.count(marker) != 1 or not closing or digest((marker + body + closing).encode()) != sha:
            raise ValueError(f"reviewed dispatcher LLBC drifted: {marker.strip()}")
        verified[marker] = body
    return verified


def charge_parameters(bodies):
    kinds = re.findall(r" = ContractCostType::(\w+) \{", bodies[ENTRY])
    iterations = re.findall(r"BudgetImpl\}::charge[^\n]+const (\d+)u64,", bodies[BUDGET])
    if len(kinds) != 1 or len(iterations) != 1 or bodies[ENTRY].count(" = Option::None {") != 1:
        raise ValueError("expected the pinned cost kind, count, and absent input")
    return kinds[0], int(iterations[0])


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    refcell = output / "refcell"
    check_refcell(argparse.Namespace(**{**vars(args), "output": refcell}))
    refcell_report = refcell / "refcell-effects.json"
    lifecycle = json.loads(refcell_report.read_text())
    protocol = lifecycle["protocol"]
    revision = lifecycle["host_revision"]
    if protocol == 28:
        sources, wasmi_core = PROTOCOL_28_SOURCES, PROTOCOL_28_WASMI_CORE
    else:
        sources, wasmi_core = SOURCES, WASMI_CORE
    source = output / "source"
    entry_hash = archive(args.host.resolve(), revision, source, sources, wasmi_core)
    charon = args.charon.resolve()
    llbc = output / "charge.llbc"
    command = [charon, "cargo", "--preset=aeneas", "--precise-drops", "--sysroot", "default",
               "--dest-file", llbc, "--start-from", "crate::vm::dispatch::native_dispatch_charge"]
    for item in OPAQUE:
        command.extend(("--opaque", item))
    for item in INCLUDE:
        command.extend(("--include", item))
    command.extend(("--", "-p", "soroban-env-host", "--lib", "--locked"))
    with (output / "charon.log").open("w") as log:
        subprocess.run(command, cwd=source, env={**os.environ, "GIT_REVISION": revision},
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    if json.loads(llbc.read_bytes())["has_errors"]:
        raise ValueError("Charon reported errors in the dispatch charge LLBC")
    pretty = subprocess.check_output(
        [charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc], text=True,
    )
    (output / "charge.llbc.txt").write_text(pretty)
    kind, count = charge_parameters(reviewed_bodies(pretty))
    with (output / "aeneas-direct.log").open("w") as log:
        direct = subprocess.run(
            [args.aeneas.resolve(), "-backend", "lean", "-dest", output / "direct", "-abort-on-error", llbc],
            stdout=log, stderr=subprocess.STDOUT, check=False,
        )

    proof = refcell / "native-budget/proof"
    parameters = proof / "NativeBudget/DispatchChargeMir.lean"
    parameters.write_text(
        "import NativeBudget.Code.Types\nopen Aeneas.Std\nnamespace NativeBudget.DispatchChargeMir\n"
        "def kind : NativeBudget.Code.stellar_xdr.generated.contract_cost_type.ContractCostType"
        f" := .{kind}\ndef iterations : U64 := {count}#u64\nend NativeBudget.DispatchChargeMir\n"
    )
    bridge = proof / "NativeBudget/DispatchCharge.lean"
    bridge.write_bytes((ROOT / "examples/native-dispatch-charge/Bridge.lean").read_bytes())
    audit = proof / "NativeBudget.lean"
    audit.write_text("import NativeBudget.DispatchCharge\n" + audit.read_text() +
                     "".join(f"#audit_soroban_theorem {name}\n" for name in THEOREMS))
    subprocess.run(["lake", "build"], cwd=proof, check=True)

    report = {
        "scope": "reviewed-llbc-dispatch-charge-and-trap-projection",
        "protocol": protocol,
        "host_revision": revision,
        "upstream_sources_sha256": sources,
        "extraction_entry_sha256": entry_hash,
        "wasmi_core_lock": wasmi_core,
        "reviewed_bodies_sha256": REVIEWED,
        "llbc_sha256": digest(llbc.read_bytes()),
        "pretty_llbc_sha256": digest(pretty.encode()),
        "parameters": {"kind": kind, "iterations": count, "input": None},
        "aeneas_direct_exit_status": direct.returncode,
        "bridge_sha256": digest(bridge.read_bytes()),
        "generated_lean_sha256": digest(parameters.read_bytes()),
        "assumptions": ["live Rc referents", "RefCell normal-path projection", "Wasmi host-error box payload"],
        "checked_theorems": THEOREMS,
        "refcell_report": str(refcell_report.relative_to(output)),
        "refcell_report_sha256": digest(refcell_report.read_bytes()),
    }
    evidence = output / "native-dispatch-charge.json"
    evidence.write_text(json.dumps(report, indent=2) + "\n")
    print(evidence)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--protocol", type=int, choices=(28, 30), default=30)
    for name in ("host", "output", "charon", "aeneas", "aeneas-library"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    try:
        check(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native dispatch charge check failed: {error}\n")


if __name__ == "__main__":
    main()
