#!/usr/bin/env python3
"""Extract and audit the pinned Soroban U256 arithmetic kernels."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile
import tomllib

from extract import ROOT, build_package, digest, install_external_models


REVISION = "6e6c4a87f46c7fdab0c2e2be82901b1e32378223"
EXAMPLE = ROOT / "examples/native-u256"
HOST_RS = "soroban-env-host/src/host.rs"
ENTRY = "soroban-env-host/src/host/num.rs"
ENV = "soroban-env-common/env.json"
SOURCES = {
    HOST_RS: "29dab11703256fe8fa58cf1f76556540325a8ca55beec6f75b75539d0d74f44e",
    ENTRY: "db5c486082fc7c58daba77fb9690801c6e68601b3db7a6a2de9ed04590327d3a",
    "soroban-env-common/src/num.rs": "9242b8a3eeb918cbc602ecbb6e185b3d8bc6cacf27bb50d35c7aad767de5ff0c",
    ENV: "1d923c53304031a6d77a5f1a555f6aca75f91a123eb1f82e53f8dbf0d2efe534",
    "Cargo.lock": "0a92c289e8e92833a3be8d35acc40a6dcbafab608d9c357df94151041255530f",
}
ETHNUM_NAME = "ethnum"
ETHNUM_VERSION = "1.5.3"
ETHNUM_CHECKSUM = "40404c3f5f511ec4da6fe866ddf6a717c309fdbb69fbbad7b0f3edab8f2e835f"
OPERATIONS = {"add": ("n", "H", "Int256AddSub"), "sub": ("o", "I", "Int256AddSub"), "mul": ("p", "J", "Int256Mul")}
ETHNUM_ROOTS = {
    f"ethnum::uint::api::{{ethnum::uint::U256}}::{method}_{op}"
    for op in OPERATIONS for method in ("checked", "overflowing")
} | {
    "ethnum::intrinsics::native::add::uaddc",
    "ethnum::intrinsics::native::sub::usubc",
    "ethnum::intrinsics::native::mul::umulc",
    "ethnum::intrinsics::native::mul::umulddi3",
}
EXTERNAL_FUNCTIONS = {
    f"core::mem::maybe_uninit::{{core::mem::maybe_uninit::MaybeUninit<T>}}::{name}"
    for name in ("uninit", "write", "assume_init")
} | {
    "core::ops::bit::{impl core::ops::bit::BitAnd<u128, u128> for &'_0 u128}::bitand",
    "core::ops::bit::{impl core::ops::bit::Shr<u32, u128> for &'_0 u128}::shr",
}
EXTERNAL_TYPES = {"core::mem::maybe_uninit::MaybeUninit"}
NAME = "NativeU256"


def archive_host(host, destination):
    destination.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "-C", host, "archive", REVISION], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", destination], stdin=archive, check=True)
    for name, expected in SOURCES.items():
        if digest(destination / name) != expected:
            raise ValueError(f"pinned Soroban source drifted: {name}")
    packages = tomllib.loads((destination / "Cargo.lock").read_text())["package"]
    ethnum = [p for p in packages if p["name"] == ETHNUM_NAME]
    if len(ethnum) != 1 or (ethnum[0]["version"], ethnum[0]["checksum"]) != (ETHNUM_VERSION, ETHNUM_CHECKSUM):
        raise ValueError("the pinned Soroban ethnum dependency changed")
    return ethnum[0]


def check_imports(source):
    host = re.sub(r"\s+", "", (source / HOST_RS).read_text())
    modules = json.loads((source / ENV).read_text())["modules"]
    functions = {f["export"]: f for m in modules if m["export"] == "i" for f in m["functions"]}
    imports = {}
    for op, (trapping, nullable, cost) in OPERATIONS.items():
        for id_, prefix, suffix, returned in ((trapping, "", "", "U256Val"), (nullable, "checked_", ",checked", "Val")):
            name = f"u256_{prefix}{op}"
            invocation = f"impl_bignum_host_fns!({name},checked_{op},U256,U256Val,U256Val,{cost}{suffix});"
            actual = functions.get(id_, {})
            if (host.count(invocation) != 1 or actual.get("name") != name or actual.get("return") != returned
                    or [arg["type"] for arg in actual.get("args", [])] != ["U256Val", "U256Val"]):
                raise ValueError(f"pinned invocation or import changed: i/{id_} {name}")
            imports[f"i/{id_}"] = {"name": name, "cost_type": cost, "kernel": f"checked_{op}"}
    return imports


def check_ethnum(source, crate, env, cargo_args, destination):
    cfg = subprocess.check_output(["rustc", "--print", "cfg"], cwd=source, env=env, text=True)
    if 'target_endian="little"' not in cfg.splitlines():
        raise ValueError("this extracted proof uses the native little-endian limb representation")
    if digest(crate) != ETHNUM_CHECKSUM:
        raise ValueError("the ethnum archive does not match the Soroban lockfile checksum")
    graph = subprocess.check_output(
        ["cargo", "build", "--unit-graph", "-Z", "unstable-options", *cargo_args], cwd=source, env=env,
    )
    (destination / "cargo-unit-graph.json").write_bytes(graph)
    units = json.loads(graph)["units"]
    unit_ids = {item["pkg_id"] for item in units if "ethnum@" in item["pkg_id"]}
    if len(unit_ids) != 1 or not next(iter(unit_ids)).endswith(f"#{ETHNUM_NAME}@{ETHNUM_VERSION}"):
        raise ValueError("the actual Soroban Cargo build graph did not select the pinned ethnum dependency")
    units = [item for item in units if item["pkg_id"] in unit_ids]
    if any(item["features"] for item in units):
        raise ValueError("the proof expects the native ethnum kernels with no features enabled")
    paths = {Path(item["target"]["src_path"]).parent.parent for item in units}
    prefix = Path(f"{ETHNUM_NAME}-{ETHNUM_VERSION}")
    checked = 0
    with tarfile.open(crate, "r:gz") as archive:
        for member in archive.getmembers():
            path = Path(member.name).relative_to(prefix)
            if not member.isfile() or (path.parts[0] != "src" and path.name != "Cargo.toml"):
                continue
            original = archive.extractfile(member).read()
            if any((root / path).read_bytes() != original for root in paths):
                raise ValueError(f"the compiled ethnum source differs from the locked archive: {path}")
            checked += 1
    if not checked:
        raise ValueError("no compiled ethnum sources were checked")
    return checked


def add_roots(source):
    entry = source / ENTRY
    wrappers = "".join(f"""
#[allow(dead_code)]
pub(crate) fn soroban_checked_{op}(a: U256, b: U256) -> Option<U256> {{
    a.checked_{op}(b)
}}
""" for op in OPERATIONS)
    entry.write_bytes(entry.read_bytes() + ("\nuse soroban_env_common::U256;\n" + wrappers).encode())
    return digest(entry)


def check(args):
    destination = args.output.resolve()
    if destination.exists() and (not destination.is_dir() or any(destination.iterdir())):
        raise ValueError(f"choose an empty output directory: {destination}")
    source = destination / "source"
    lock = archive_host(args.host.resolve(), source)
    imports = check_imports(source)
    env = {**os.environ, "GIT_REVISION": REVISION, "RUSTUP_TOOLCHAIN": args.rust_toolchain}
    cargo_args = ["-p", "soroban-env-host", "--lib", "--locked"]
    source_count = check_ethnum(source, args.ethnum_crate.resolve(), env, cargo_args, destination)
    entry_hash = add_roots(source)
    charon, aeneas = args.charon.resolve(), args.aeneas.resolve()
    llbc = destination / "uint256.llbc"
    roots = [f"crate::host::num::soroban_checked_{op}" for op in OPERATIONS]
    command = [charon, "cargo", "--preset=aeneas", "--sysroot", "default", "--dest-file", llbc, "--include", "ethnum"]
    for root in roots:
        command.extend(("--start-from", root))
    with (destination / "charon.log").open("w") as log:
        subprocess.run([*command, "--", *cargo_args], cwd=source, env=env,
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    if json.loads(llbc.read_bytes())["has_errors"]:
        raise ValueError("Charon reported errors in the native arithmetic LLBC")
    pretty = destination / "uint256.llbc.txt"
    with pretty.open("wb") as log:
        subprocess.run([charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc], stdout=log, check=True)
    proof = destination / "proof"
    code = proof / NAME / "Code"
    code.mkdir(parents=True)
    with (destination / "aeneas.log").open("w") as log:
        subprocess.run([aeneas, "-backend", "lean", "-dest", proof, "-subdir", f"{NAME}/Code",
                        "-namespace", f"{NAME}.Code", "-split-files", "-emit-json", "-abort-on-error", llbc],
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    manifest = proof / "translation.json"
    translation = json.loads(manifest.read_text())
    methods = {item["rust_name"]: item for item in translation["functions"]}
    expected = ETHNUM_ROOTS | {f"soroban_env_host::host::num::soroban_checked_{op}" for op in OPERATIONS}
    if not expected <= set(methods) or any(methods[name]["is_opaque"] for name in expected):
        raise ValueError("a required native arithmetic method was not directly translated")
    if {item["rust_name"] for item in methods.values() if item["is_opaque"]} != EXTERNAL_FUNCTIONS:
        raise ValueError("unexpected native arithmetic function interfaces")
    if {item["rust_name"] for item in translation["types"] if item["lean_file"].endswith("_Template.lean")} != EXTERNAL_TYPES:
        raise ValueError("unexpected native arithmetic type interfaces")
    missing, interfaces = install_external_models(code, EXAMPLE / "SourceModels")
    if missing:
        raise ValueError(f"missing native arithmetic interface models: {missing}")
    bridge = EXAMPLE / "Bridge.lean"
    shutil.copyfile(bridge, proof / f"{NAME}.lean")
    audit = [line.removeprefix("#audit_soroban_theorem ") for line in bridge.read_text().splitlines()
             if line.startswith("#audit_soroban_theorem ")]
    needed = {f"{NAME}.Bridge.checked_{op}_matches" for op in OPERATIONS}
    if not needed <= set(audit):
        raise ValueError("the proof must audit each extracted arithmetic result")
    build_package(argparse.Namespace(name=NAME, aeneas_library=args.aeneas_library), proof)
    subprocess.run(["lake", "build"], cwd=proof, check=True)
    report = {
        "scope": "pinned-soroban-u256-kernel-correspondence",
        "host_revision": REVISION,
        "source_sha256": SOURCES,
        "ethnum_lock": lock,
        "ethnum_sources_checked": source_count,
        "cargo_unit_graph_sha256": digest(destination / "cargo-unit-graph.json"),
        "rust_toolchain": args.rust_toolchain,
        "imports": imports,
        "instrumented_host_sha256": entry_hash,
        "llbc_sha256": digest(llbc),
        "pretty_llbc_sha256": digest(pretty),
        "charon_sha256": digest(charon),
        "aeneas_sha256": digest(aeneas),
        "translation_sha256": digest(manifest),
        "generated_lean_sha256": {p.name: digest(p) for p in (code / "Types.lean", code / "Funs.lean")},
        "external_models_sha256": interfaces,
        "proof_sha256": digest(bridge),
        "checked_theorems": audit,
        "boundaries": [
            "little-endian ethnum 1.5.3 native kernels with no features enabled",
            "Rust MaybeUninit write and initialized read, and borrowed primitive bit operation interfaces",
            "Host budget, operand decoding, result encoding and Wasmi import dispatcher are external to the kernel proof",
        ],
    }
    report_path = destination / "native-u256.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(report_path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("host", "output", "ethnum-crate", "charon", "aeneas", "aeneas-library"):
        parser.add_argument(f"--{option}", type=Path, required=True)
    parser.add_argument("--rust-toolchain", default="nightly-2026-09-17")
    try:
        check(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native U256 audit failed: {error}\n")


if __name__ == "__main__":
    main()
