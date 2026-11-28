#!/usr/bin/env python3
"""Check shared-Host x/3 and x/8 dispatch and observe both pinned native Wasm imports."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess

from test_native_dispatch_control import specialize
from test_native_dispatch_u32_wire import DISPATCH_SOURCE, check_host_binding
from test_native_dispatch_x2_shared_host import ROOT, digest, verify_hash
from test_native_ledger_context import HOST, LEDGER_HELPER, LEDGER_INFO, SOURCES as LEDGER_SOURCES
from test_native_linker_x2 import HOST_SOURCES, VM, packages, pinned_source


EXAMPLE = ROOT / "examples/native-dispatch-ledger-getters"
NAMESPACE = "NativeDispatchLedgerGetters"
GETTERS = {
    "3": ("get_ledger_sequence", "sequence", "ledger_sequence_matches"),
    "8": ("get_max_live_until_ledger", "max_live_until", "max_live_until_matches"),
}
PROOFS = {
    "Getter": ("getter_matches_shared_read", "prepareGetter_matches", "unavailable_traps", "max_live_until_overflow_traps"),
    "Dispatch": ("runReceipts_matches_modeled", "extracted_matches_modeled", "runShared_writeback",
                 "extracted_matches_shared_host"),
}
CASES = {
    "x/3 sequence": 123_456,
    "x/8 deadline": 123_555,
    "x/8 zero TTL": 123_456,
    "x/3 U32 max": 2**32 - 1,
    "x/8 deadline U32 max": 2**32 - 1,
    "x/8 deadline overflow": None,
    "x/3 contended ledger": None,
    "x/8 contended ledger": None,
    "x/3 missing ledger": None,
    "x/8 missing ledger": None,
}


def read(path):
    return json.loads(path.read_bytes())


def check_inputs(args, revision):
    x2_report = args.x2 / "native-dispatch-x2.json"
    shared_report = args.shared_host / "native-dispatch-x2-shared-host.json"
    shared = read(shared_report)
    if (shared["host_revision"] != revision or
            "NativeDispatchX2.SharedHost.extracted_dispatcher_matches_shared_host" not in shared["checked_theorems"]):
        raise ValueError("expected the audited single-Host x/2 composition")
    verify_hash(x2_report, shared["input_reports_sha256"][x2_report.name])
    shared_module = args.shared_host / "proof/NativeDispatchX2/SharedHost.lean"
    verify_hash(shared_module, shared["proof_source_sha256"])
    verify_hash(ROOT / "examples/native-dispatch-x2/SharedHost.lean", shared["proof_source_sha256"])

    x2 = read(x2_report)
    if x2["host_revision"] != revision:
        raise ValueError("the x/2 receipts use the wrong host revision")
    for file, expected in x2["component_reports_sha256"].items():
        verify_hash(args.x2 / file, expected)
    ledger = args.x2 / "ledger/ledger/native-ledger-context.json"
    shared_ledger = read(args.x2 / "ledger/native-ledger-shared-borrow.json")
    verify_hash(ledger, shared_ledger["native_ledger_report_sha256"])
    dispatch = read(args.x2 / "dispatcher/native-dispatch-control.json")
    extraction = args.x2 / "dispatcher" / dispatch["extraction"]["file"]
    verify_hash(extraction, dispatch["extraction"]["sha256"])
    translated = read(extraction)
    ledger_data = read(ledger)
    for field, (method, theorem, getter_proof) in GETTERS.items():
        wrapper = f"NativeDispatchControl.{theorem}"
        if (dispatch["imports"].get(f"x/{field}") != wrapper or wrapper not in translated["checked_theorems"] or
                f"NativeLedgerContext.Bridge.{getter_proof}" not in ledger_data["checked_theorems"]):
            raise ValueError(f"missing audited native wrapper or getter for x/{field} ({method})")
    return ledger_data, dispatch, shared_ledger["rust_toolchain"], {
        path.name: digest(path) for path in (shared_report, x2_report, ledger, extraction)
    }


def check_sources(args, inventory, output, ledger, dispatch):
    lock, _ = pinned_source(args, inventory, output)
    sources = {**HOST_SOURCES, **{path: LEDGER_SOURCES[path] for path in (HOST, LEDGER_HELPER, LEDGER_INFO)}}
    for path, expected in sources.items():
        verify_hash(output / path, expected)
    check_host_binding(output)
    dispatch_source = (output / DISPATCH_SOURCE).read_bytes()
    if sha256(specialize(dispatch_source)).hexdigest() != dispatch["projection_sha256"]:
        raise ValueError("the pinned typed dispatcher projection changed")

    bindings = [(module["export"], function) for module in read(output / "soroban-env-common/env.json")["modules"]
                for function in module["functions"]]
    host = (output / HOST).read_bytes()
    for field, (method, _, _) in GETTERS.items():
        matches = [(module, row) for module, row in bindings if (module, row["export"]) == ("x", field)]
        if len(matches) != 1:
            raise ValueError(f"expected one native binding for x/{field}")
        _, row = matches[0]
        if (row["name"], row["args"], row["return"], set(row)) != (
            method, [], "U32Val", {"export", "name", "args", "return", "docs"},
        ):
            raise ValueError(f"the native binding for x/{field} is not the pinned nullary U32 getter")
        signature = (rb"^    fn " + method.encode() +
                     rb"\(\s*&self,\s*_vmcaller: &mut VmCaller<Host>,?\s*\) -> Result<U32Val, Self::Error> "
                     rb"(\{\n.*?^    \})")
        bodies = re.findall(signature, host, flags=re.MULTILINE | re.DOTALL)
        if len(bodies) != 1 or sha256(bodies[0]).hexdigest() != ledger["getter_body_sha256"][method]:
            raise ValueError(f"the native getter body changed for x/{field}")
    return lock, sources


def run_native(args, inventory, output, ledger, dispatch, toolchain):
    source = output / "source"
    lock, sources = check_sources(args, inventory, source, ledger, dispatch)
    vm = source / VM
    vm.write_bytes(vm.read_bytes() + b"\n\n" + (EXAMPLE / "probe.rs").read_bytes())
    fixture_path = output / "fixtures"
    fixture_path.mkdir()
    template = (ROOT / "examples/native-linker-x2/version.wat").read_text()
    fixtures = []
    for field, (method, _, _) in GETTERS.items():
        wat = fixture_path / f"x{field}.wat"
        wasm = wat.with_suffix(".wasm")
        wat.write_text(template.replace('"x" "2"', f'"x" "{field}"').replace("$ledger_version", f"${method}"))
        subprocess.run([args.wat2wasm, "--enable-annotations", wat, "-o", wasm], check=True)
        fixtures.append(wasm)
    runtime = output / "runtime"
    (runtime / "src").mkdir(parents=True)
    (runtime / "Cargo.toml").write_text(
        '[package]\nname = "native_ledger_getters"\nversion = "0.0.0"\nedition = "2021"\n\n'
        '[dependencies]\nsoroban-env-host = { path = "../source/soroban-env-host" }\n'
    )
    (runtime / "src/main.rs").write_text(
        'fn main() -> Result<(), Box<dyn std::error::Error>> {\n'
        '    let modules = std::env::args_os().skip(1).map(std::fs::read).collect::<Result<Vec<_>, _>>()?;\n'
        '    soroban_env_host::vm::native_ledger_getters_probe(&modules[0], &modules[1])?;\n'
        '    Ok(())\n}\n'
    )
    (runtime / "Cargo.lock").write_bytes(lock)
    env = {**os.environ, "RUSTUP_TOOLCHAIN": toolchain, "GIT_REVISION": inventory["host_revision"]}
    with (output / "runtime.log").open("w") as log:
        subprocess.run(["cargo", "build"], cwd=runtime, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        resolved = {item for item in packages((runtime / "Cargo.lock").read_text()) if item[0] != "native_ledger_getters"}
        if not resolved <= packages(lock.decode()):
            raise ValueError("the native probe resolved a package outside the pinned lock")
        result = subprocess.run(["cargo", "run", "--locked", "--", *fixtures], cwd=runtime, env=env,
                                stdout=subprocess.PIPE, stderr=log, text=True, check=True)
    expected = [
        (f"{label}: Context/InternalError word=0x0000000700000203 dispatch=1" if value is None else
         f"{label}: U32 {value} word=0x{((value << 32) | 4):016x} dispatch=1") for label, value in CASES.items()
    ]
    (output / "native-observations.txt").write_text(result.stdout)
    if result.stdout.splitlines() != expected:
        raise ValueError("the pinned VM observed unexpected getter outputs or dispatch charges")
    return sources, {"fixture_sha256": {path.name: digest(path) for path in fixtures}, "observations": expected,
                     "probe_source_sha256": digest(EXAMPLE / "probe.rs"),
                     "runtime_lock_sha256": digest(runtime / "Cargo.lock")}


def check_proofs(args, output):
    module = output / NAMESPACE
    module.mkdir(parents=True)
    imports = [args.x2 / folder / ".lake/build/lib/lean" for folder in (
        "wire/proof", "wire/value-abi/proof", "errors/proof", "fuel/proof", "fuel/wasmi/proof",
        "charge/refcell/native-budget/proof", "dispatcher/proof", "fuel-error/proof", "linker/proof",
    )]
    paths = (output, args.shared_host / "proof", *imports)
    env = {**os.environ, "LEAN_PATH": os.pathsep.join(map(str, paths))}
    for name, proofs in PROOFS.items():
        source = EXAMPLE / f"{name}.lean"
        requested = [f"#audit_soroban_theorem {NAMESPACE}.{theorem}" for theorem in proofs]
        if [line for line in source.read_text().splitlines() if line.startswith("#audit_soroban_")] != requested:
            raise ValueError(f"the requested numeral getter audits changed in {source}")
        target = module / source.name
        shutil.copyfile(source, target)
        subprocess.run(["lake", "env", "lean", f"--root={output}", "-o", target.with_suffix(".olean"), target],
                       cwd=args.x2 / "ledger/ledger/proof", env=env, check=True)


def check(args):
    for name in ("x2", "shared_host", "output"):
        setattr(args, name, getattr(args, name).resolve())
    output = args.output
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    inventory = read(ROOT / "coverage/protocol-30.json")
    revision = inventory["host_revision"]
    ledger, dispatch, toolchain, inputs = check_inputs(args, revision)
    sources, observations = run_native(args, inventory, output, ledger, dispatch, toolchain)
    check_proofs(args, output / "proof")
    report = output / "native-dispatch-ledger-getters.json"
    report.write_text(json.dumps({
        "scope": "pinned-x3-x8-normal-dispatch-with-shared-Host-typed-receipts",
        "host_revision": revision, "protocol": inventory["protocol"], "rust_toolchain": toolchain,
        "input_reports_sha256": inputs, "host_sources_sha256": sources,
        "imports": {f"x/{field}": details[0] for field, details in GETTERS.items()},
        "checked_theorems": [f"{NAMESPACE}.{theorem}" for proofs in PROOFS.values() for theorem in proofs],
        "proof_sources_sha256": {name: digest(EXAMPLE / f"{name}.lean") for name in PROOFS},
        "native_probe": observations,
        "boundaries": [
            "live Rust pointer, field and shared RefCell projections, nonoverflowing Host clone and nonfinal drop",
            "diagnostics disabled, canonical U32Val ABI, metering enabled and idle initial budget for metered agreement",
            "the typed theorem begins at dispatcher entry; the compiled Wasm fixtures are native observations",
        ],
    }, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for argument in ("host", "engine", "x2", "shared-host", "output"):
        parser.add_argument(f"--{argument}", type=Path, required=True)
    parser.add_argument("--wat2wasm", default="wat2wasm")
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native ledger getter audit failed: {error}\n")
