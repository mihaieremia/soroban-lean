#!/usr/bin/env python3
"""Audit the pinned Wasmi Store fuel errors and their Soroban host trap payloads."""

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

from extract import ROOT, build_package, digest
from extract_native_dispatch import DISPATCH_SHA256, DISPATCH_SOURCE, REFILL
from test_native_wasmi_dispatch import read_source, require
from test_native_wasmi_integer import ARCHIVE_SHA256, ENGINE_SHA256, VERSION, verify_lock


NAME = "NativeDispatchFuelError"
EXAMPLE = ROOT / "examples/native-dispatch-fuel-error"
FUEL = "soroban-env-host/src/vm/fuel_refillable.rs"
VAL = "soroban-env-common/src/val.rs"
SOURCES = {
    FUEL: "b8e65b7971534028a2e4f2e865653cee23252a4b750ba5c9da35071b7b1cb110",
    VAL: "c236111a028b7dcde91dfc1e816ed22f5eabe94b95499d03fccf089a73b6ef8e",
    DISPATCH_SOURCE: DISPATCH_SHA256,
    "soroban-env-host/src/host/error.rs": "6d4fa87584f3dc60588f83ac2bc359f8b89f6ca2b89b6bbfc34a32f854155faa",
    "soroban-env-common/src/error.rs": "efd9f516f411d55dd01a22e33f3418068d82c715290382e98a5cba4f58bdc46e",
}
XDR_VERSION = "30.0.0"
XDR_SHA256 = "56f2fb2008b42fc746c0f6b46e375600068dd91f07748e9f1737c6341a2255f2"
ROOT_FN = "crate::vm::fuel_refillable::native_fuel_error_as_trap"
CONVERSION = (
    "soroban_env_common::error::{impl From<soroban_wasmi::error::Error> for "
    "soroban_env_common::error::Error}::from"
)
EXHAUSTED = f"{CONVERSION}::EXCEEDED_LIMIT\nfn EXCEEDED_LIMIT() -> soroban_env_common::error::Error"
MINOR_BITS = "soroban_env_common::val::MINOR_BITS\nfn MINOR_BITS() -> usize"
TAG_BITS = "soroban_env_common::val::TAG_BITS\nfn TAG_BITS() -> usize"
REVIEWED = {
    "soroban_env_host::vm::fuel_refillable::native_fuel_error_as_host":
        "d870438629b06e0d487b871d28dbd603cc7d84c8d28a479a3aabb069740058c1",
    "soroban_env_host::vm::fuel_refillable::native_fuel_error_as_trap":
        "f9ab36b999331e986eed22a337385a547cda0cd8206d45822e6d50d4162ae35b",
    "soroban_env_host::host::error::{impl From<T> for soroban_env_host::host::error::HostError}::from":
        "15911e9eea474bd42e594f4e83b74ce316ba93aa3b41bb23c2509f5053d50209",
    CONVERSION: "f8ffd2e4292e5a3f8bcaea6b58efe67257c7656c5ec33f995c0e25d4d4ec1727",
    EXHAUSTED: "1c01c01c2f734e97daf51e26c96b5ce6dd001638c139a64f35e6c1336177d743",
    "soroban_env_common::error::{soroban_env_common::error::Error}::from_type_and_code":
        "6aed9fb53e2644ba78d67590cb6e72f9f1b8dab7519526551aa2a0b907110e77",
    "soroban_env_common::error::{soroban_env_common::error::Error}::from_major_minor":
        "5e5eafa9031d2874a6829d9859a5f0c45264bfaac2595f379a5e697b5a5963ae",
    "soroban_env_common::val::{Val}::from_major_minor_and_tag":
        "22bcaf836044777f11d8f833dcff1de99c35dc6adb4cab93e7db8de016478811",
    "soroban_env_common::val::{Val}::from_body_and_tag":
        "1e141e15d7b6891e465c44eecc0546b5e8c98136db67cca37d7d3667d58e5b73",
    MINOR_BITS: "5adcff2effd46c7a64e5bb520d91190e7667456b7e6b15c28bc35b2446f05515",
    TAG_BITS: "6d1594d23f4f3fb789c9192412205310ff0ad5c2ab62ad3169ed65c6a4d313ed",
    "wasmi_core::trap::{Trap}::with_reason": "a8ab18653611f32915eec775779ebe5917c41a0c2988442faa3bb17485a62e77",
    "wasmi_core::trap::{impl From<E> for Trap}::from":
        "92f81f2ce1fa442c28e608e31bc6b09ab3c06109af6b0c7daf783e486f025991",
    "wasmi_core::trap::TrapReason": "81229792dd38434a7007b9c18fba4b2b451786d1f1c1faa0a8fa3694c415d82c",
    "soroban_wasmi::store::FuelError": "7e6d342bbfab2b0c69b04f34fa0da3af329952209e6a319cf6f4be9e5950c90d",
    "core::convert::{impl Into<U> for T}::into":
        "c9880ed312ae57ed9396c6bf907b2058ea2245af400fb133627569938e0f92b9",
}
INCLUDE = (
    "core::convert::{impl core::convert::From<_> for _}::from",
    "core::convert::{impl core::convert::Into<_> for _}::into",
    "wasmi_core::trap", "soroban_env_common::error", "soroban_env_common::val",
    "soroban_wasmi::error::Error", "soroban_wasmi::store::FuelError",
)
OPAQUE = ("crate::host::error::DebugInfo", "crate::events")
THEOREMS = [f"{NAME}.{name}" for name in (
    "boxed_preserves_host_error", "fuel_metering_disabled", "out_of_fuel", "fuel_error_trap_payload",
)]


def archive_host(host, revision, source):
    source.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "-C", host, "archive", revision], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", source], stdin=archive, check=True)
    for path, expected in SOURCES.items():
        if digest(source / path) != expected:
            raise ValueError(f"unexpected pinned source hash: {path}")
    entry = source / FUEL
    original = entry.read_text()
    expression = "HostError::from(wasmi::Error::Store(fe))"
    if original.count(expression) != 2:
        raise ValueError("the pinned add/reset fuel error conversion changed")
    dispatcher = (source / DISPATCH_SOURCE).read_text()
    require(dispatcher, DISPATCH_SOURCE, REFILL.decode(), [])
    require(dispatcher, DISPATCH_SOURCE,
            "FuelRefillable::return_fuel_to_host(&mut caller, &host).map_err(|he| Trap::from(he))?;", [])
    entry.write_text(original + f"""

#[allow(dead_code)]
pub(crate) fn native_fuel_error_as_host(error: FuelError) -> HostError {{
    {expression.replace("(fe)", "(error)")}
}}

#[allow(dead_code)]
pub(crate) fn native_fuel_error_as_trap(error: FuelError) -> wasmi::core::Trap {{
    wasmi::core::Trap::from(native_fuel_error_as_host(error))
}}
""")
    return digest(entry)


def audit_llbc(args, source, output, env):
    llbc = output / "fuel-error.llbc"
    command = [args.charon, "cargo", "--preset=aeneas", "--sysroot", "default", "--dest-file", llbc,
               "--start-from", ROOT_FN]
    for flag, entries in (("--include", INCLUDE), ("--opaque", OPAQUE)):
        for name in entries:
            command.extend((flag, name))
    command.extend(("--", "-p", "soroban-env-host", "--lib", "--locked"))
    with (output / "charon.log").open("w") as log:
        subprocess.run(command, cwd=source, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    if json.loads(llbc.read_bytes())["has_errors"]:
        raise ValueError("Charon reported errors in the fuel adapter LLBC")
    pretty_path = output / "fuel-error.llbc.txt"
    with pretty_path.open("w") as pretty:
        subprocess.run([args.charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc],
                       stdout=pretty, check=True)
    pretty = pretty_path.read_text()
    bodies = {}
    for name, expected in REVIEWED.items():
        marker = f"// Full name: {name}\n"
        body, closing, _ = pretty.partition(marker)[2].partition("\n}\n")
        if pretty.count(marker) != 1 or not closing or sha256((marker + body + closing).encode()).hexdigest() != expected:
            raise ValueError(f"reviewed fuel adapter LLBC drifted: {name}")
        bodies[name] = body
    direct = output / "direct"
    direct.mkdir()
    with (output / "aeneas-direct.log").open("w") as log:
        result = subprocess.run([args.aeneas, "-backend", "lean", "-dest", direct, "-abort-on-error", llbc],
                                stdout=log, stderr=subprocess.STDOUT, check=False)
    return bodies, digest(llbc), digest(pretty_path), result.returncode


def only(pattern, text):
    matches = re.findall(pattern, text, re.MULTILINE)
    if len(matches) != 1:
        raise ValueError(f"expected one occurrence of {pattern}")
    return matches[0]


def extract_mappings(args, source, bodies, engine_version):
    engine = f"soroban-wasmi-{engine_version}"
    trap, trap_hash = read_source(args.crate, f"wasmi_core-{VERSION}", "src/trap.rs", ARCHIVE_SHA256)
    store, store_hash = read_source(args.engine, engine, "src/store.rs", ENGINE_SHA256)
    kind, kind_hash = read_source(args.xdr, f"stellar-xdr-{XDR_VERSION}",
                                  "src/generated/sc_error_type.rs", XDR_SHA256)
    code, code_hash = read_source(args.xdr, f"stellar-xdr-{XDR_VERSION}",
                                  "src/generated/sc_error_code.rs", XDR_SHA256)
    require(trap, "src/trap.rs", "Self::with_reason(TrapReason::Host(Box::new(host_error)))", [])
    fuel_enum = only(r"^pub enum FuelError \{([\s\S]*?)^\}", store)
    variants = re.findall(r"^    (\w+),$", fuel_enum, re.MULTILINE)
    if variants != ["FuelMeteringDisabled", "OutOfFuel"]:
        raise ValueError("the pinned Wasmi FuelError variants changed")
    store_start = "\n        soroban_wasmi::error::Error::Store => {"
    store_block, after, _ = bodies[CONVERSION].partition(store_start)[2].partition(
        "\n        soroban_wasmi::error::Error::Func => {")
    if not after or "FuelError::OutOfFuel => {" not in store_block or "_0 = read EXCEEDED_LIMIT" not in store_block:
        raise ValueError("the pinned Store branch did not return the exhausted constant")
    bits = [int(only(r"const (\d+)usize", bodies[key])) for key in (MINOR_BITS, TAG_BITS)]
    if bits != [24, 8]:
        raise ValueError("native packing widths differ from the Lean value ABI")
    tag = int(only(r"^    Error = (\d+),$", (source / VAL).read_text()))

    cases = {}
    for label, block in zip(variants, (store_block, bodies[EXHAUSTED]), strict=True):
        kind_name = only(r" = ScErrorType::(\w+) \{", block)
        code_name = only(r" = ScErrorCode::(\w+) \{", block)
        kind_id = int(only(rf"^    {kind_name} = (\d+),$", kind))
        code_id = int(only(rf"^    {code_name} = (\d+),$", code))
        cases[label] = {"type": kind_name, "code": code_name, "type_id": kind_id, "code_id": code_id,
                        "word": f"0x{(code_id << 32) | (kind_id << 8) | tag:016x}"}
    return cases, tag, {"src/trap.rs": trap_hash, "src/store.rs": store_hash,
                        "src/generated/sc_error_type.rs": kind_hash, "src/generated/sc_error_code.rs": code_hash}


def check_lean(args, output, mappings, tag):
    proof = output / "proof"
    package = proof / NAME
    package.mkdir(parents=True)
    disabled, exhausted = (mappings[name] for name in ("FuelMeteringDisabled", "OutOfFuel"))
    pinned = package / "Pinned.lean"
    pinned.write_text(
        "import SorobanLean.Host.RuntimeVal\n\n"
        f"namespace {NAME}.Pinned\n\nopen SorobanLean.Host\n\n"
        f"def disabled : ScError := ⟨{disabled['type_id']}, {disabled['code_id']}⟩\n"
        f"def exhausted : ScError := ⟨{exhausted['type_id']}, {exhausted['code_id']}⟩\n"
        f"def errorTag : BitVec 8 := {tag}\n\nend {NAME}.Pinned\n"
    )
    adapter = EXAMPLE / "Adapter.lean"
    audit = [line.removeprefix("#audit_soroban_theorem ") for line in adapter.read_text().splitlines()
             if line.startswith("#audit_soroban_theorem ")]
    if audit != THEOREMS:
        raise ValueError("the fuel adapter proof audits changed")
    shutil.copyfile(adapter, proof / f"{NAME}.lean")
    build_package(argparse.Namespace(name=NAME, aeneas_library=args.aeneas_library), proof)
    subprocess.run(["lake", "build"], cwd=proof, check=True)
    return digest(pinned), digest(adapter)


def check_runtime(output, mappings, lock, engine_version, env):
    runtime = output / "runtime"
    (runtime / "src").mkdir(parents=True)
    (runtime / "Cargo.toml").write_text(
        '[package]\nname = "native_dispatch_fuel_error"\nversion = "0.0.0"\nedition = "2021"\n\n'
        '[dependencies]\nsoroban-env-host = { path = "../source/soroban-env-host" }\n'
        f'wasmi = {{ package = "soroban-wasmi", version = "={engine_version}" }}\n'
    )
    shutil.copyfile(EXAMPLE / "probe.rs", runtime / "src/main.rs")
    (runtime / "Cargo.lock").write_bytes(lock)
    with (output / "runtime-build.log").open("w") as log:
        subprocess.run(["cargo", "build"], cwd=runtime, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    # The independent binary only changes the workspace root. Every selected
    # upstream package must retain the host lock's source and checksum.
    def packages(data):
        return {tuple(entry.get(key) for key in ("name", "version", "source", "checksum"))
                for entry in tomllib.loads(data)["package"] if entry["name"] != "native_dispatch_fuel_error"}

    if not packages((runtime / "Cargo.lock").read_text()) <= packages(lock.decode()):
        raise ValueError("the runtime probe resolved a package outside the host lock")
    with (output / "runtime-build.log").open("a") as log:
        result = subprocess.run(["cargo", "run", "--locked"], cwd=runtime, env=env,
                                stdout=subprocess.PIPE, stderr=log, text=True, check=True)
    expected = [f"{row['type']}/{row['code']} {row['word']}" for row in mappings.values()]
    if result.stdout.splitlines() != expected:
        raise ValueError("native Store/HostError/Trap behavior differs from the reviewed mapping")
    observations = output / "runtime.txt"
    observations.write_text(result.stdout)
    return digest(observations), digest(runtime / "Cargo.lock")


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    revision = inventory["host_revision"]
    engine = inventory["wasmi"]
    lock = verify_lock(args.host, inventory)
    xdr = [(p["version"], p.get("checksum")) for p in tomllib.loads(lock.decode())["package"]
           if p["name"] == "stellar-xdr"]
    if xdr != [(XDR_VERSION, XDR_SHA256)]:
        raise ValueError("the host lockfile changed its Stellar XDR dependency")
    source = output / "source"
    projection = archive_host(args.host, revision, source)
    env = {**os.environ, "GIT_REVISION": revision}
    bodies, llbc, pretty, aeneas_status = audit_llbc(args, source, output, env)
    mappings, tag, upstream = extract_mappings(args, source, bodies, engine)
    pinned, adapter = check_lean(args, output, mappings, tag)
    toolchain = subprocess.check_output([args.charon, "toolchain-version"], text=True).strip()
    runtime, runtime_lock = check_runtime(output, mappings, lock, engine, {**env, "RUSTUP_TOOLCHAIN": toolchain})
    evidence = output / "native-dispatch-fuel-error.json"
    evidence.write_text(json.dumps({
        "scope": "reviewed-llbc-store-error-and-normal-host-trap-payload",
        "host_revision": revision,
        "host_lock_sha256": digest(source / "Cargo.lock"),
        "upstream_sources_sha256": SOURCES | upstream,
        "projection_sha256": projection,
        "wasmi_archive_sha256": ENGINE_SHA256,
        "wasmi_core_archive_sha256": ARCHIVE_SHA256,
        "stellar_xdr_archive_sha256": XDR_SHA256,
        "reviewed_bodies_sha256": REVIEWED,
        "llbc_sha256": llbc,
        "pretty_llbc_sha256": pretty,
        "direct_aeneas_exit_status": aeneas_status,
        "charon_sha256": digest(args.charon),
        "aeneas_sha256": digest(args.aeneas),
        "rust_toolchain": toolchain,
        "checked_theorems": THEOREMS,
        "pinned_lean_sha256": pinned,
        "adapter_lean_sha256": adapter,
        "mappings": mappings,
        "runtime_stdout_sha256": runtime,
        "runtime_lock_sha256": runtime_lock,
        "runtime_probe_sha256": digest(EXAMPLE / "probe.rs"),
        "interpretation_boundaries": [
            "Wasmi Store error branches and the two fuel variants recorded in the pinned Rust and LLBC",
            "normal successful Box allocation and Wasmi host trait-object payload projection",
            "diagnostic info presence only; the original HostError conversion sets it to None",
        ],
    }, indent=2) + "\n")
    print(evidence)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("host", "output", "engine", "crate", "xdr", "charon", "aeneas", "aeneas-library"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    args = parser.parse_args()
    for name in ("host", "engine", "crate", "xdr", "charon", "aeneas", "aeneas_library"):
        setattr(args, name, getattr(args, name).resolve())
    try:
        check(args)
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native dispatch fuel error audit failed: {error}\n")


if __name__ == "__main__":
    main()
