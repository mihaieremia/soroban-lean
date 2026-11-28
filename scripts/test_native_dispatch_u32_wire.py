#!/usr/bin/env python3
"""Audit validation and Wasmi I64 encoding of a pinned U32Val import return."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from extract_native_dispatch import DISPATCH_SHA256, DISPATCH_SOURCE, ROOT
from test_native_value_abi import SOURCES as VAL_SOURCES, OBJECT_MODEL_SOURCES


NAME = "NativeDispatchU32"
EXAMPLE = ROOT / "examples/native-dispatch-u32-wire"
COMMON = "soroban-env-common/src"
ENV = f"{COMMON}/env.rs"
HOST = "soroban-env-host/src/host.rs"
SOURCES = {
    **VAL_SOURCES, **OBJECT_MODEL_SOURCES,
    DISPATCH_SOURCE: DISPATCH_SHA256,
    HOST: "29dab11703256fe8fa58cf1f76556540325a8ca55beec6f75b75539d0d74f44e",
    "soroban-env-common/env.json": "1d923c53304031a6d77a5f1a555f6aca75f91a123eb1f82e53f8dbf0d2efe534",
}
ROOTS = ("proof_dispatch_validate_u32", "proof_dispatch_marshal_u32", "proof_dispatch_u32_wire")
OPAQUE = (
    "crate::host", "soroban_env_common::val::_::is_good",
    "soroban_env_common::object::_::try_from",
    "soroban_env_common::num::_::try_marshal_from_value",
    "soroban_env_common::val::_::try_marshal_from_value",
    "crate::vm::dispatch::RelativeObjectConversion::try_marshal_from_relative_value",
    "crate::vm::dispatch::proof_dispatch_trap_from_host_error",
    "soroban_env_common::env::proof_dispatch_invalid_value",
)
INCLUDE = (
    "soroban_env_common::env::_::check_env_arg", "soroban_env_common::env::EnvBase::check_val_integrity",
    "soroban_env_common::val", "soroban_env_common::num", "soroban_env_common::object",
    "soroban_wasmi::value::Value",
)
TRANSPARENT = {
    **{f"vm.dispatch.{name}": DISPATCH_SOURCE for name in ROOTS},
    "soroban_env_common.num.U32Val.Insts.Soroban_env_commonEnvCheckedEnvArg.check_env_arg": ENV,
    "soroban_env_common.env.EnvBase.check_val_integrity.default": ENV,
    "soroban_env_common.num.U32Val.Insts.Soroban_env_commonValWasmiMarshal.marshal_from_self": f"{COMMON}/num.rs",
    "soroban_env_common.val.Val.Insts.Soroban_env_commonValWasmiMarshal.marshal_from_self": f"{COMMON}/val.rs",
    "vm.dispatch.RelativeObjectConversion.absolute_to_relative.default": DISPATCH_SOURCE,
    "vm.dispatch.RelativeObjectConversion.marshal_relative_from_self.default": DISPATCH_SOURCE,
}
THEOREMS = tuple(f"{NAME}.Bridge.{name}" for name in (
    "canonical_validity_projection", "validate_passes_original_value",
    "canonical_default_integrity", "relative_marshal_preserves_bits",
    "canonical_return_matches",
))
LINKED = f"{NAME}.Linked.x2_return_uses_native_integrity"


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def archive(host, revision, source):
    source.mkdir(parents=True)
    with tempfile.TemporaryFile() as stream:
        subprocess.run(["git", "-C", str(host.resolve()), "archive", revision], stdout=stream, check=True)
        stream.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", str(source)], stdin=stream, check=True)
    for name, expected in SOURCES.items():
        if digest(source / name) != expected:
            raise ValueError(f"unexpected pinned source: {name}")


def add_roots(source):
    dispatch = source / DISPATCH_SOURCE
    original = dispatch.read_bytes()
    prefix = b"                    let res = match res {\n                        Ok(ok) => {\n"
    separator = b"\n                        },\n                        Err(hosterr) => {"
    if original.count(prefix) != 1:
        raise ValueError("cannot isolate the pinned successful return arm")
    arm, end, _ = original.partition(prefix)[2].partition(separator)
    if not end:
        raise ValueError("cannot find the end of the pinned return arm")
    arm = b"\n".join(line.removeprefix(b"                        ") for line in arm.splitlines())
    if arm.count(b"ok.check_env_arg(&host)?") != 1 or arm.count(b"ok.marshal_relative_from_self(&host)?") != 1:
        raise ValueError("the pinned arm no longer checks and marshals the result")
    arm = arm.replace(b"check_env_arg(&host)?", b"check_env_arg(env).map_err(proof_dispatch_trap_from_host_error)?")
    arm = arm.replace(b"marshal_relative_from_self(&host)", b"marshal_relative_from_self(host)")
    # Prevent extraction of the unreachable HostError-to-Trap downcast machinery.
    # The helper invokes the same From implementation as the original question mark.
    relative = b"self.absolute_to_relative(host)?"
    if original.count(relative) != 1:
        raise ValueError("cannot isolate the pinned relative conversion error boundary")
    projected = original.replace(
        relative, b"self.absolute_to_relative(host).map_err(proof_dispatch_trap_from_host_error)?",
    )
    wrappers = b"""
#[allow(dead_code)]
pub(crate) fn proof_dispatch_trap_from_host_error(error: HostError) -> Trap {
    Trap::from(error)
}

#[allow(dead_code)]
pub(crate) fn proof_dispatch_validate_u32<E: crate::Env>(value: U32Val, env: &E) -> Result<U32Val, E::Error> {
    value.check_env_arg(env)
}

#[allow(dead_code)]
pub(crate) fn proof_dispatch_marshal_u32(value: U32Val, env: &Host) -> Result<Value, Trap> {
    value.marshal_relative_from_self(env)
}

#[allow(dead_code)]
pub(crate) fn proof_dispatch_u32_wire<E: crate::Env<Error = HostError>>(
    ok: U32Val, env: &E, host: &Host,
) -> Result<(i64,), Trap> {
"""
    dispatch.write_bytes(projected + wrappers + arm + b"\n}\n")

    # Keep the original invalid-value error expression behind a named adapter.
    # This avoids duplicate generated discriminant instances when linking the ABI proof.
    env = source / ENV
    original = env.read_bytes()
    invalid_value = b"""Error::from_type_and_code(
                ScErrorType::Value,
                ScErrorCode::InvalidInput,
            )"""
    if original.count(invalid_value) != 1:
        raise ValueError("cannot isolate the pinned invalid-value constructor")
    projected = original.replace(invalid_value, b"proof_dispatch_invalid_value()")
    constructor = b" ".join(invalid_value.split())
    env.write_bytes(projected + b"\nfn proof_dispatch_invalid_value() -> Error {\n    " + constructor + b"\n}\n")


def check_host_binding(source):
    host = (source / HOST).read_text()
    implementations = re.findall(r"(?ms)^impl EnvBase for Host \{\n(.*?)^\}", host)
    if len(implementations) != 1 or "fn check_val_integrity" in implementations[0]:
        raise ValueError("Host does not inherit the pinned EnvBase default")
    dispatch = (source / DISPATCH_SOURCE).read_text()
    if dispatch.count("impl RelativeObjectConversion for U32Val {}") != 1:
        raise ValueError("U32Val no longer inherits identity relative conversion")
    env = (source / ENV).read_text()
    if env.count("impl_checkedenvarg_for_val_or_wrapper!(U32Val);") != 1:
        raise ValueError("U32Val does not select the checked Val wrapper")


def check_wasmi_value(translation):
    name = f"{NAME}.Code.soroban_wasmi.value.Value"
    value, = (item for item in translation["types"] if item["lean_name"] == name)
    path = Path(value["source"]["file"])
    suffix = "soroban-wasmi-0.31.1-soroban.29.0.0/src/value.rs"
    expected = "db85ba62950c44f802228673a4f2c876dddfe5cc9386db1f55cc216767d009e3"
    if not path.as_posix().endswith(f"/{suffix}") or "External" in value["lean_file"]:
        raise ValueError("Wasmi's original Value enum was not translated")
    if path.is_relative_to("/cargo/registry/src"):
        cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")).resolve()
        path = cargo_home / path.relative_to("/cargo")
    if digest(path) != expected:
        raise ValueError("unexpected pinned Wasmi Value source hash")
    return {"source": suffix, "sha256": expected}


def tooling(args):
    return [token for name in ("charon", "aeneas", "aeneas_library") if (value := getattr(args, name)) is not None
            for token in (f"--{name.replace('_', '-')}", str(value.resolve()))]


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    target, = [row for row in inventory["targets"] if row["id"] == "host:get_ledger_version"]
    if (target["import"], target["parameters"], target["result"]) != (["x", "2"], [], "U32Val"):
        raise ValueError("the pinned x/2 import signature changed")
    revision = inventory["host_revision"]
    source = output / "source"
    archive(args.host, revision, source)
    check_host_binding(source)
    add_roots(source)
    proof = output / "proof"
    command = [
        sys.executable, str(ROOT / "scripts/extract.py"),
        "--manifest", str(source / "Cargo.toml"), "--output", str(proof), "--name", NAME,
        "--cargo-arg=-p", "--cargo-arg=soroban-env-host", "--cargo-arg=--lib", "--cargo-arg=--locked",
        "--bridge", str(EXAMPLE / "Bridge.lean"), "--external-models", str(EXAMPLE / "SourceModels"), "--check",
    ]
    for flag, names in (("--root", tuple(f"crate::vm::dispatch::{name}" for name in ROOTS)),
                        ("--opaque", OPAQUE), ("--include-rust", INCLUDE), ("--theorem", THEOREMS)):
        for name in names:
            command.extend((flag, name))
    subprocess.run(command + tooling(args), check=True, env={**os.environ, "GIT_REVISION": revision})

    extraction = proof / "extraction.json"
    evidence = json.loads(extraction.read_text())
    translation = json.loads((proof / "translation.json").read_text())
    if not evidence["lean_build_checked"] or evidence["checked_theorems"] != list(THEOREMS):
        raise ValueError("the extraction did not audit the dispatcher wire theorems")
    if evidence["translated_local_sources_sha256"].get(DISPATCH_SOURCE) != digest(source / DISPATCH_SOURCE):
        raise ValueError("the extraction used a different dispatcher projection")
    translated = {item["lean_name"]: item for item in translation["functions"]}
    for name, file in TRANSPARENT.items():
        item = translated.get(f"{NAME}.Code.{name}")
        if not item or item["is_opaque"] or item["source"]["file"] != file:
            raise ValueError(f"the native return method was not translated: {name}")
    wasmi_value = check_wasmi_value(translation)

    value_abi = output / "value-abi"
    subprocess.run([
        sys.executable, str(ROOT / "scripts/test_native_value_abi.py"),
        "--host", str(args.host.resolve()), "--output", str(value_abi), *tooling(args),
    ], check=True)
    abi_evidence = value_abi / "proof/extraction.json"
    abi = json.loads(abi_evidence.read_text())
    required_abi = {"NativeValAbi.Bridge.integrity_matches", "NativeValAbi.Bridge.default_integrity_matches"}
    if not required_abi <= set(abi["checked_theorems"]):
        raise ValueError("the pinned Val ABI check did not audit the return validation dependencies")
    search_path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], text=True, cwd=proof).strip()
    abi_path = value_abi / "proof/.lake/build/lib/lean"
    subprocess.run(["lean", str(EXAMPLE / "Linked.lean")], cwd=proof, check=True,
                   env={**os.environ, "LEAN_PATH": os.pathsep.join((search_path, str(abi_path)))})

    report = {
        "scope": "pinned-x/2-successful-return-validation-and-wasmi-i64",
        "protocol": inventory["protocol"], "host_revision": revision,
        "pinned_sources_sha256": SOURCES, "wasmi_value": wasmi_value,
        "projected_sources_sha256": {file: digest(source / file) for file in (DISPATCH_SOURCE, ENV)},
        "host_binding": "Host inherits EnvBase::check_val_integrity and U32Val inherits identity relative conversion.",
        "projection": "Validate via the generic Env interface and marshal via the pinned Host interface. "
        "Unreachable HostError-to-Trap and invalid-value constructors use named opaque adapters.",
        "external_functions": sorted(item["lean_name"] for item in translation["functions"] if item["is_opaque"]),
        "checked_theorems": [*evidence["checked_theorems"], LINKED],
        "projection_report_sha256": digest(extraction),
        "value_abi_report_sha256": digest(abi_evidence),
        "linked_proof_sha256": digest(EXAMPLE / "Linked.lean"),
    }
    report_path = output / "native-dispatch-u32-wire.json"
    report_path.write_text(json.dumps(report, indent=2) + "\n")
    print(report_path)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--charon", type=Path)
    parser.add_argument("--aeneas", type=Path)
    parser.add_argument("--aeneas-library", type=Path)
    try:
        check(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native U32 return audit failed: {error}\n")


if __name__ == "__main__":
    main()
