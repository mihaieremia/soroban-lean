#!/usr/bin/env python3
"""Audit the pinned Caller, Host and Budget reference-counted projections."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile
import tomllib

from extract import ROOT, digest, executable
from extract_native_dispatch import DISPATCH_SHA256, DISPATCH_SOURCE
from test_native_refcell_effects import CHARON_VERSION, RUST_TOOLCHAIN, STD_SOURCES
from test_native_wasmi_dispatch import read_source, require
from test_native_wasmi_integer import ENGINE_SHA256, verify_lock


NAME = "NativeDispatchRc"
EXAMPLE = ROOT / "examples/native-dispatch-rc"
FUEL = "soroban-env-host/src/vm/fuel_refillable.rs"
SOURCES = {
    DISPATCH_SOURCE: DISPATCH_SHA256,
    FUEL: "b8e65b7971534028a2e4f2e865653cee23252a4b750ba5c9da35071b7b1cb110",
    "soroban-env-host/src/host.rs": "29dab11703256fe8fa58cf1f76556540325a8ca55beec6f75b75539d0d74f44e",
    "soroban-env-host/src/budget.rs": "2ce3d7ba5c0c1ad1593a4e76c2ab1b7d88d5aede0501e875dd99902f8346fe80",
}
RUST_SOURCES = {
    **STD_SOURCES,
    "core/src/mem/mod.rs": "540e0e52d02daeb5451bf70394b47607f58eb36153c9f575d93db27435bc786f",
}
WRAPPERS = {
    "native_dispatch_clone_rc": "(caller: &wasmi::Caller<Host>) -> Host {\n    caller.data().clone()\n}",
    "native_dispatch_drop_clone_rc": "(caller: &wasmi::Caller<Host>) {\n"
    "    let host = native_dispatch_clone_rc(caller);\n    drop(host);\n}",
    "native_dispatch_budget_rc": "(host: &Host) -> &crate::budget::Budget {\n"
    "    crate::budget::AsBudget::as_budget(host)\n}",
    "native_dispatch_budget_clone_rc": "(host: &Host) -> crate::budget::Budget {\n"
    "    host.budget_cloned()\n}",
    "native_dispatch_ledger_rc": "(host: &Host) -> Result<std::cell::Ref<'_, Option<crate::LedgerInfo>>, "
    "HostError> {\n    host.try_borrow_ledger()\n}",
}
INCLUDE = (
    "alloc::rc", "core::ptr::non_null", "soroban_wasmi::func::caller", "soroban_wasmi::store",
    "core::mem::drop", "crate::events::diagnostic::DiagnosticLevel",
)
OPAQUE = (
    "crate::events", "alloc::rc::_::drop_slow", "crate::host::metered_clone",
    "crate::host::error::_::error", "crate::host::error::_::err",
)
INC = "alloc::rc::RcInnerPtr::inc_strong"
DROP = "alloc::rc::{impl Drop for Rc<T>}::drop"
REVIEWED = {
    "pub fn core::mem::drop<T>": "4159b5fc7718386c143969acfe80fa83d45c8a4a9a1705c78ac43b17367058fb",
    "pub fn soroban_wasmi::store::{Store<T>}::data<": "9c5f55324785c125c96f84e0144cea1eb7d2dcecaa6358bb60c6e63cba0a8090",
    "pub fn soroban_wasmi::func::caller::{Caller<'a, T>}::data<": "bdbfc5720968a81eae84e9e490897c2b7d719051a84952432a46300b3fbbc9f7",
    DROP: "742ce59026c4c764f87b8815898c46652df7c0797e4cff4152785be04ed095a3",
    "alloc::rc::Rc::{impl Destruct for Rc<T>}::drop_glue": "102fd0bd9b6a5f14925791d7236ced7b9c9405867e15dc26aa703b0c36c760af",
    "alloc::rc::{impl Deref<T> for Rc<T>}::deref": "30ed47bd41099676f9393853b748bf9e6af1a61caaff818e5a100621b3bf75f6",
    INC: "e1bf64795dbf3a25a0806046b15d18479088d981695e025094424b066d41e5ba",
    "alloc::rc::{impl Clone for Rc<T>}::clone": "11301d4cbc4bc27135a1a779883ec90d436fa80d0ea91d307ae2eca116a53b07",
    "soroban_env_host::budget::{impl Clone for Budget}::clone": "10af6d928e66afc8e7bab29e9c665de9a54babe5a5e45a15d886a9b3752de7fe",
    "soroban_env_host::budget::Budget::{impl Destruct for Budget}::drop_glue": "92d3eaeb7094db88e68cb1ff9792c9dc422feb766b975e6a12af58655185858d",
    "soroban_env_host::host::Host::{impl Destruct for Host}::drop_glue": "b0e04791a2d87f40d4ff9c46718a0d1b40323b58456214533387ae1081b4648b",
    "soroban_env_host::host::{Host}::budget_ref": "16f5e113f0f7c67a73667ff850ae76806b281f2bbad45ba59d2e9dfe1ae45056",
    "soroban_env_host::budget::{impl AsBudget for Host}::as_budget": "3103d23a094ed577ca2d8aa78b265fe059ceb6e5baedd506b0481be892fb265a",
    "soroban_env_host::host::{impl Clone for Host}::clone": "b87ec73103b98c9cc6786ea14fcd70ae20acd162fff4e77aaf9bad605a68af47",
    "soroban_env_host::host::{Host}::try_borrow_ledger": "50feee0154a505a4528a46a4a48aea9954bc0aace35020dc352972f7c8b22993",
    "soroban_env_host::host::{Host}::budget_cloned": "66170db57cf590d4b5f313e84d630c7d1688000233ee40c27efea6919de06825",
} | {
    f"soroban_env_host::vm::dispatch::{wrapper}": expected
    for wrapper, expected in zip(WRAPPERS, (
        "5bc4b727de1e259f08824585af39791e6603c12aeb04f9a099989814f19460c0",
        "d4b4a165a20bb63a87d6f557babf43e8fd6ac47cba0728828e2959e8b0414a3a",
        "5818176082a321f5444d2e5b5d8830beae0c6fbb3a345d3f7acfd6f6787b8434",
        "960f1574d820a9cb1a1186a3ed3dcaf465a425f53707bc5b485413af4ea254cc",
        "0839c8e4ec61a05ad5219df98fc7a3be24272813c4d4916046d90b06b6cb48df",
    ), strict=True)
}
THEOREMS = [f"{NAME}.{theorem}" for theorem in (
    "clone_caller_same_locations", "budget_cloned_same_allocation", "clone_drop_restores_referent",
    "dispatcher_drop_preserves_shared_writes", "clone_drop_preserves_shared_writes",
)]


def archive_host(host, source, revision):
    source.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "-C", host, "archive", revision], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", source], stdin=archive, check=True)
    for path, expected in SOURCES.items():
        if digest(source / path) != expected:
            raise ValueError(f"unexpected pinned Host source hash: {path}")
    dispatch = source / DISPATCH_SOURCE
    original = dispatch.read_text()
    require(original, DISPATCH_SOURCE, "let host = caller.data().clone();", [])
    require((source / FUEL).read_text(), FUEL, "host.as_budget()\n            .bulk_charge", [])
    dispatch.write_text(original + "".join(
        f"\n#[allow(dead_code)]\npub(crate) fn {name}{body}\n" for name, body in WRAPPERS.items()
    ))
    return digest(dispatch)


def toolchain(charon):
    if subprocess.check_output([charon, "version"], text=True).strip() != CHARON_VERSION:
        raise ValueError(f"use Charon {CHARON_VERSION}")
    if subprocess.check_output([charon, "toolchain-version"], text=True).strip() != RUST_TOOLCHAIN:
        raise ValueError(f"use Rust {RUST_TOOLCHAIN}")
    sysroot = Path(subprocess.check_output([charon, "toolchain-path"], text=True).strip())
    for path, expected in RUST_SOURCES.items():
        if digest(sysroot / "lib/rustlib/src/rust/library" / path) != expected:
            raise ValueError(f"unexpected Rust source hash: {path}")


def audit_llbc(args, source, output, env):
    llbc = output / "dispatch-rc.llbc"
    command = [args.charon, "cargo", "--preset=aeneas", "--precise-drops", "--sysroot", "default", "--dest-file", llbc]
    for flag, items in (
        ("--start-from", [f"crate::vm::dispatch::{name}" for name in WRAPPERS if name != "native_dispatch_clone_rc"]),
        ("--include", INCLUDE), ("--opaque", OPAQUE),
    ):
        for item in items:
            command.extend((flag, item))
    command.extend(("--", "-p", "soroban-env-host", "--lib", "--locked"))
    with (output / "charon.log").open("w") as log:
        subprocess.run(command, cwd=source, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    translated = json.loads(llbc.read_bytes())
    if translated["has_errors"]:
        raise ValueError("Charon reported errors in the Rc paths")
    targets = translated["translated"]["target_information"]
    if len(targets) != 1:
        raise ValueError("expected one Charon target for the Rc paths")
    target, width = targets[0]["key"], 8 * targets[0]["value"]["target_pointer_size"]
    pretty = output / "dispatch-rc.llbc.txt"
    with pretty.open("w") as file:
        subprocess.run([args.charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc],
                       stdout=file, check=True)
    text = pretty.read_text()
    bodies = {}
    for name, expected in REVIEWED.items():
        marker = name if name.startswith("pub fn ") else f"// Full name: {name}\n"
        body, end, _ = text.partition(marker)[2].partition("\n}\n")
        if text.count(marker) != 1 or not end or sha256((marker + body + end).encode()).hexdigest() != expected:
            raise ValueError(f"reviewed Rc LLBC body drifted: {name}")
        bodies[name] = body
    constants = {"pointerWidth": width}
    for field, body, operator in (("cloneStep", INC, "+"), ("dropStep", DROP, "-")):
        matches = re.findall(rf"wrap\.{re.escape(operator)} const (\d+)usize", bodies[body])
        if len(matches) != 1:
            raise ValueError(f"expected one Rc counter step in {body}")
        constants[field] = int(matches[0])
    direct = output / "direct"
    direct.mkdir()
    with (output / "aeneas-direct.log").open("w") as log:
        result = subprocess.run([args.aeneas, "-backend", "lean", "-dest", direct, "-abort-on-error", llbc],
                                stdout=log, stderr=subprocess.STDOUT, check=False)
    return target, constants, digest(llbc), digest(pretty), result.returncode


def check_lean(output, constants):
    proof = output / "proof"
    module = proof / NAME
    module.mkdir(parents=True)
    pinned = module / "Pinned.lean"
    pinned.write_text(f"namespace {NAME}.Pinned\n\n" + "".join(
        f"def {name} : Nat := {value}\n" for name, value in constants.items()
    ) + f"\nend {NAME}.Pinned\n")
    bridge = EXAMPLE / "Bridge.lean"
    audits = [line.removeprefix("#audit_soroban_theorem ") for line in bridge.read_text().splitlines()
              if line.startswith("#audit_soroban_theorem ")]
    if audits != THEOREMS:
        raise ValueError("the native Rc proof audits changed")
    shutil.copyfile(bridge, proof / f"{NAME}.lean")
    shutil.copyfile(ROOT / "lean-toolchain", proof / "lean-toolchain")
    (proof / "lakefile.toml").write_text(
        f'name = "native_dispatch_rc"\ndefaultTargets = ["{NAME}"]\n\n[[lean_lib]]\nname = "{NAME}"\n\n'
        f'[[require]]\nname = "soroban_lean"\npath = {json.dumps(str(ROOT))}\n'
    )
    subprocess.run(["lake", "build"], cwd=proof, check=True)
    return digest(pinned), digest(bridge)


def check_runtime(output, lock, engine, env):
    runtime = output / "runtime"
    (runtime / "src").mkdir(parents=True)
    (runtime / "Cargo.toml").write_text(
        '[package]\nname = "native_dispatch_rc"\nversion = "0.0.0"\nedition = "2021"\n\n'
        '[dependencies]\nsoroban-env-host = { path = "../source/soroban-env-host" }\n'
        f'wasmi = {{ package = "soroban-wasmi", version = "={engine}" }}\n'
    )
    probe = EXAMPLE / "probe.rs"
    shutil.copyfile(probe, runtime / "src/main.rs")
    (runtime / "Cargo.lock").write_bytes(lock)
    with (output / "runtime.log").open("w") as log:
        subprocess.run(["cargo", "build"], cwd=runtime, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)

        def dependencies(text):
            return {tuple(entry.get(key) for key in ("name", "version", "source", "checksum"))
                    for entry in tomllib.loads(text)["package"] if entry["name"] != "native_dispatch_rc"}

        if not dependencies((runtime / "Cargo.lock").read_text()) <= dependencies(lock.decode()):
            raise ValueError("the native probe resolved dependencies outside the pinned lock")
        result = subprocess.run(["cargo", "run", "--locked"], cwd=runtime, env=env, stdout=subprocess.PIPE,
                                stderr=log, text=True, check=True)
    observations = output / "runtime.txt"
    observations.write_text(result.stdout)
    return {"output": result.stdout.strip(), "output_sha256": digest(observations), "probe_sha256": digest(probe),
            "lock_sha256": digest(runtime / "Cargo.lock")}


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    args.charon = Path(executable(args.charon, "charon"))
    args.aeneas = Path(executable(args.aeneas, "aeneas"))
    toolchain(args.charon)
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    revision, engine = inventory["host_revision"], inventory["wasmi"]
    lock = verify_lock(args.host, inventory)
    wasmi_sources = {}
    for file in ("src/func/caller.rs", "src/store.rs"):
        _, wasmi_sources[file] = read_source(args.engine, f"soroban-wasmi-{engine}", file, ENGINE_SHA256)

    source = output / "source"
    projection = archive_host(args.host, source, revision)
    env = {**os.environ, "GIT_REVISION": revision, "RUSTUP_TOOLCHAIN": RUST_TOOLCHAIN}
    target, constants, llbc, pretty, direct = audit_llbc(args, source, output, env)
    pinned, bridge = check_lean(output, constants)
    runtime = check_runtime(output, lock, engine, env)
    report = output / "native-dispatch-rc.json"
    report.write_text(json.dumps({
        "scope": "live-caller-host-rc-alias-budget-and-ledger-field-projections",
        "host_revision": revision, "host_lock_sha256": sha256(lock).hexdigest(), "host_sources_sha256": SOURCES,
        "wasmi_sources_sha256": wasmi_sources, "wasmi_archive_sha256": ENGINE_SHA256,
        "rust_toolchain": RUST_TOOLCHAIN, "rust_target": target, "rust_sources_sha256": RUST_SOURCES,
        "projection_sha256": projection, "reviewed_llbc_bodies_sha256": REVIEWED,
        "llbc_sha256": llbc, "pretty_llbc_sha256": pretty,
        "charon_sha256": digest(args.charon), "aeneas_sha256": digest(args.aeneas), "direct_aeneas_exit_status": direct,
        "projection_constants": constants, "pinned_lean_sha256": pinned, "bridge_lean_sha256": bridge,
        "checked_theorems": THEOREMS, "runtime": runtime,
        "bounds": ["live shared Rc allocation and Rust raw-pointer and field projection laws",
                   "ordinary clone without strong-count overflow and nonfinal drop",
                   "successful RefCell effects modeled as updates to the projected referents"],
    }, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for argument in ("host", "output", "engine", "charon", "aeneas"):
        parser.add_argument(f"--{argument}", type=Path, required=True)
    try:
        check(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native dispatch Rc audit failed: {error}\n")
