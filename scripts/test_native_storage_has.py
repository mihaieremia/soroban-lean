#!/usr/bin/env python3
"""Extract and verify the enforcing-mode ledger presence lookup."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from extract import ROOT, build_package, executable, install_external_models
from test_native_refcell_effects import CHARON_VERSION, RUST_TOOLCHAIN


NAME = "NativeStorageHas"
EXAMPLE = ROOT / "examples/native-storage-has"
HOST = "soroban-env-host/src/host.rs"
STORAGE = "soroban-env-host/src/storage.rs"
CONVERSION = "soroban-env-host/src/host/conversion.rs"
FRAME = "soroban-env-host/src/host/frame.rs"
DATA_HELPER = "soroban-env-host/src/host/data_helper.rs"
VAL = "soroban-env-common/src/val.rs"
STORAGE_TYPE = "soroban-env-common/src/storage_type.rs"
SOURCES = {
    HOST: "29dab11703256fe8fa58cf1f76556540325a8ca55beec6f75b75539d0d74f44e",
    STORAGE: "03831101eefc0fa9957ec690152f932aec42b3f9b7282e4a60da813dd756e3aa",
    "soroban-env-host/src/e2e_invoke.rs": "3ae8d07e58e898ec8144c5127bc3435427d45591fd72c04ca6fe747f66ea0de4",
    FRAME: "55fce1dfc160bdff39bb5ea7d9d57b8a7eb0edcc21d94b253544d7f0645e9221",
    DATA_HELPER: "24f431604013d735654eec72c0fec8e41ff4dd9b3e353dbc0a641450062fa64b",
    CONVERSION: "bccb03358f834c0558e7b077de23643c2a5cb2bbf13b427612c63c34a59a93f4",
    "soroban-env-host/src/host/metered_clone.rs": "e987eab2736380414d73d6d353743c42410751fac027630a9172fd6e812c1469",
    "soroban-env-host/src/budget.rs": "2ce3d7ba5c0c1ad1593a4e76c2ab1b7d88d5aede0501e875dd99902f8346fe80",
    "soroban-env-host/src/host/metered_map.rs": "f81c4b76b8487f4f6d849751cd26353bf8778ecf0916266cf2e5fb09fd2e5b5c",
    "soroban-env-host/src/host/error.rs": "6d4fa87584f3dc60588f83ac2bc359f8b89f6ca2b89b6bbfc34a32f854155faa",
    STORAGE_TYPE: "056d61661c117c628f61dbc1307aa76a72254c69be680d9508f9e5598a977bc0",
    VAL: "c236111a028b7dcde91dfc1e816ed22f5eabe94b95499d03fccf089a73b6ef8e",
    "soroban-env-common/src/error.rs": "efd9f516f411d55dd01a22e33f3418068d82c715290382e98a5cba4f58bdc46e",
    "soroban-env-common/env.json": "1d923c53304031a6d77a5f1a555f6aca75f91a123eb1f82e53f8dbf0d2efe534",
}
OPAQUE = (
    "core::cell", "crate::host", "crate::budget", "crate::storage::_::decorate_storage_error",
    "stellar_xdr::generated::sc_val::ScVal", "crate::storage::_::from_instance_xdr",
    "stellar_xdr::generated::sc_contract_instance::ScContractInstance",
)
LOOKUP_METHODS = {
    "storage.Footprint.enforce_access": "Footprint",
    "storage.Storage.check_supported_ledger_key_type": "Storage",
    "storage.Storage.prepare_read_only_access": "Storage",
    "storage.Storage.try_get_host_ledger_entry": "Storage",
    "storage.Storage.has": "Storage",
}
KEY_METHODS = (
    "storage_key_for_address", "storage_key_from_scval", "storage_key_from_val",
)
INSTANCE_METHODS = {
    "host.frame.Host.maybe_init_instance_storage": (FRAME, "host::frame::{Host}::maybe_init_instance_storage"),
    "host.data_helper.Host.with_instance_storage": (DATA_HELPER, "host::data_helper::{Host}::with_instance_storage"),
    "host.Host.native_has_contract_data": (HOST, "host::{Host}::native_has_contract_data"),
}
ABI_METHODS = {
    "soroban_env_common.val.Val.from_bool": (VAL, "val::{Val}::from_bool"),
    "soroban_env_common.val.Val.from_body_and_tag": (VAL, "val::{Val}::from_body_and_tag"),
    "stellar_xdr.generated.contract_data_durability.ContractDataDurability.Insts.CoreConvertTryFromStorageTypeError.try_from": (
        STORAGE_TYPE, "storage_type::{impl TryFrom<StorageType, Error> for ContractDataDurability}::try_from"
    ),
}
XDR_ENUMS = {
    "sc_error_type": ("ScErrorType", "91693bd388dcb8647f7c15b2005f4b002e918b2401869c44f3ca7dc4a7c03588"),
    "sc_error_code": ("ScErrorCode", "18c4a7e43d080464a9c2f87726af3a466a1e43f92fc3bf9a1a2027bc76ed4e0e"),
}
THEOREMS = tuple(f"{NAME}.Bridge.{theorem}" for theorem in (
    "enforce_access_matches", "supported_key_matches", "prepare_read_matches", "lookup_matches",
    "has_matches", "denied_before_map", "initialized_slot", "missing_slot_is_internal_error",
    "storage_key_for_address_matches", "storage_key_from_scval_matches",
    "storage_key_from_val_matches", "durable_key_then_has_matches",
    "initialize_instance_matches", "instance_read_callback_matches", "with_instance_storage_matches",
    "instance_presence_kernel_matches", "instance_presence_matches",
    "bool_val_matches", "presence_import_matches",
))


def digest(data):
    return sha256(data).hexdigest()


def archive(host, revision, source):
    source.mkdir(parents=True)
    with tempfile.TemporaryFile() as stream:
        subprocess.run(["git", "-C", host.resolve(), "archive", revision], stdout=stream, check=True)
        stream.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", source], stdin=stream, check=True)
    for path, expected in SOURCES.items():
        if digest((source / path).read_bytes()) != expected:
            raise ValueError(f"unexpected pinned storage source: {path}")
    host_file = source / HOST
    original = host_file.read_bytes()
    body, = re.findall(rb"(?ms)^    fn has_contract_data\(.*?^    \}", original)
    if b"self.try_borrow_storage_mut()?.has(&key, self, Some(k))?" not in body or b"with_instance_storage" not in body:
        raise ValueError("has_contract_data no longer dispatches to the pinned storage routes")
    callback, = re.findall(rb"(?m)^ +self\.with_instance_storage\(\|s\| ([^\r\n]+)\)\?$", body)
    lookup = b"s.map.get(&k, self)"
    if callback != b"Ok(" + lookup + b"?.is_some())":
        raise ValueError("has_contract_data instance presence callback drifted")
    # Move the pinned body to an inherent method and factor its instance lookup
    # into a typed helper. The helper is opaque to Aeneas because the metered
    # Val comparator otherwise pulls in the trait dictionary's recursive cycle.
    projected = body.replace(b"fn has_contract_data(", b"fn native_has_contract_data(", 1).replace(
        lookup, b"native_instance_storage_lookup(s, &k, self)", 1
    )
    harness = (
        b"\n#[allow(dead_code)]\n"
        b"fn native_instance_storage_lookup<'a>(\n"
        b"    values: &'a crate::storage::InstanceStorageMap,\n"
        b"    key: &Val,\n"
        b"    env: &Host,\n"
        b") -> Result<Option<&'a Val>, HostError> {\n"
        b"    values.map.get(key, env)\n"
        b"}\n\nimpl Host {\n    #[allow(dead_code)]\n"
        + projected
        + b"\n}\n"
    )
    host_file.write_bytes(original + harness)
    return digest(body), {"callback_sha256": digest(callback), "projection_sha256": digest(harness)}


def verify_translation(translation, pretty_llbc):
    functions = {item["lean_name"]: item for item in translation["functions"]}
    bodies = {}
    methods = {
        method: (STORAGE, f"storage::{{{owner}}}::{method.rsplit('.', 1)[1]}")
        for method, owner in LOOKUP_METHODS.items()
    } | {
        f"host.conversion.Host.{method}": (CONVERSION, f"host::conversion::{{Host}}::{method}")
        for method in KEY_METHODS
    } | INSTANCE_METHODS
    for method, (source, rust_path) in (methods | ABI_METHODS).items():
        item = functions.get(f"{NAME}.Code.{method}")
        local = method in methods
        if not item or item["is_local"] != local or item["is_opaque"] or item["source"]["file"] != source:
            raise ValueError(f"native storage method was not translated: {method}")
        crate = "soroban_env_host" if local else "soroban_env_common"
        raw_name = f"{crate}::{rust_path}"
        marker = f"// Full name: {raw_name}\n"
        body, close, _ = pretty_llbc.partition(marker)[2].partition("\n}\n")
        if not close or pretty_llbc.count(marker) != 1:
            raise ValueError(f"native storage LLBC body is missing: {raw_name}")
        bodies[raw_name] = digest((body + close).encode())

    types = {item["lean_name"]: item for item in translation["types"]}
    xdr_sources = {}
    for module, (enum, expected) in XDR_ENUMS.items():
        item = types.get(f"{NAME}.Code.stellar_xdr.generated.{module}.{enum}")
        if not item or "External" in item["lean_file"]:
            raise ValueError(f"native XDR enum was not translated: {enum}")
        path = Path(item["source"]["file"])
        suffix = f"stellar-xdr-30.0.0/src/generated/{module}.rs"
        if not path.as_posix().endswith(f"/{suffix}"):
            raise ValueError(f"unexpected XDR enum source: {enum}")
        if path.is_relative_to("/cargo/registry/src"):
            cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")).resolve()
            path = cargo_home / path.relative_to("/cargo")
        if digest(path.read_bytes()) != expected:
            raise ValueError(f"unexpected pinned XDR enum hash: {enum}")
        xdr_sources[suffix] = expected
    return bodies, xdr_sources


def normalize_generated_functions(path):
    """Repair namespace shadowing and mutable-reference result projections."""
    source = path.read_text()
    original = digest(source.encode())
    for method, binder, fresh, count in (
        ("storage.Footprint.enforce_access", "budget", "meter", 2),
        ("storage.Storage.prepare_read_only_access", "host", "env", 2),
        ("storage.Storage.try_get_host_ledger_entry", "host", "env", 3),
        ("storage.Storage.has", "host", "env", 3),
    ):
        pattern = rf"\ndef {re.escape(method)}\n(.*?)(?=\n/--|\nend {NAME}\.Code)"
        block = re.search(pattern, source, re.DOTALL)
        if block is None:
            raise ValueError(f"missing generated function for binder normalization: {method}")
        body, replaced = re.subn(rf"(?<![.\w]){binder}(?![.\w])", fresh, block[1])
        if replaced != count:
            raise ValueError(f"generated binder references drifted: {method}")
        source = source[:block.start(1)] + body + source[block.end(1):]
    # The translated call_once already returns its mutated Context. Preserve
    # that pair in the corresponding FnOnce dictionary's result type.
    callback = (
        "(host.data_helper.Host.with_instance_storage.closure F U) host.frame.Context\n"
        "  (core.result.Result U host.error.HostError) := {"
    )
    if source.count(callback) != 1:
        raise ValueError("generated instance-storage FnOnce dictionary shape drifted")
    source = source.replace(callback, callback.replace("HostError)", "HostError × host.frame.Context)"))
    # The shared Try model projects RefMut to its referent. The generated
    # branches discard the region writeback, leaving just the ControlFlow.
    branches = "let (cf2, _) ← core.result.Result.Insts.CoreOpsTry.branch r2"
    if source.count(branches) != 2:
        raise ValueError("generated durable storage borrow branches drifted")
    source = source.replace(branches, branches.replace("(cf2, _)", "cf2"))
    # Qualify the Rust primitive so it does not resolve to the nearby Val wrapper.
    bool_input = "def soroban_env_common.val.Val.from_bool\n  (b : Bool)"
    if source.count(bool_input) != 1:
        raise ValueError("generated Val.from_bool signature drifted")
    source = source.replace(bool_input, bool_input.replace("(b : Bool)", "(b : _root_.Bool)"))
    path.write_text(source)
    return {"original_sha256": original, "compiled_sha256": digest(source.encode())}


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    target, = (item for item in inventory["targets"] if item["id"] == "host:has_contract_data")
    if (target["import"], target["parameters"], target["result"]) != (["l", "0"], ["Val", "StorageType"], "Bool"):
        raise ValueError("the protocol-30 l/0 ABI changed")
    revision = inventory["host_revision"]
    source = output / "source"
    host_dispatch_digest, instance_callback = archive(args.host, revision, source)
    charon = executable(args.charon, "charon")
    aeneas = executable(args.aeneas, "aeneas")
    if subprocess.check_output([charon, "version"], text=True).strip() != CHARON_VERSION:
        raise ValueError(f"use Charon {CHARON_VERSION}")
    if subprocess.check_output([charon, "toolchain-version"], text=True).strip() != RUST_TOOLCHAIN:
        raise ValueError(f"use Rust {RUST_TOOLCHAIN}")

    llbc = output / "storage.llbc"
    command = [charon, "cargo", "--preset=aeneas", "--precise-drops", "--inline-anon-consts", "--sysroot", "default",
               "--dest-file", llbc, "--start-from", "crate::host::Host::native_has_contract_data",
               "--include", "crate::host::_::native_has_contract_data",
               "--include", "soroban_env_common::storage_type", "--include", "soroban_env_common::val"]
    for item in OPAQUE:
        command.extend(("--opaque", item))
    for method in KEY_METHODS:
        command.extend(("--include", f"crate::host::conversion::_::{method}"))
    for method in ("data_helper::_::with_instance_storage", "frame::_::maybe_init_instance_storage", "frame::Context"):
        command.extend(("--include", f"crate::host::{method}"))
    command.extend(("--", "-p", "soroban-env-host", "--lib", "--locked"))
    with (output / "charon.log").open("w") as log:
        subprocess.run(command, cwd=source, check=True, env={**os.environ, "GIT_REVISION": revision},
                       stdout=log, stderr=subprocess.STDOUT)
    if json.loads(llbc.read_bytes())["has_errors"]:
        raise ValueError("Charon reported errors in the storage LLBC")
    pretty = subprocess.check_output([charon, "pretty-print", "--include-safety",
                                      "--hide-storage-statements", llbc], text=True)
    (output / "storage.llbc.txt").write_text(pretty)

    proof = output / "proof"
    proof.mkdir()
    code = proof / NAME / "Code"
    with (output / "aeneas.log").open("w") as log:
        subprocess.run([aeneas, "-backend", "lean", "-eval-drops", "-dest", proof,
                        "-subdir", f"{NAME}/Code", "-namespace", f"{NAME}.Code", "-split-files",
                        "-emit-json", "-abort-on-error", llbc], cwd=source, check=True,
                       stdout=log, stderr=subprocess.STDOUT)
    translation_file = proof / "translation.json"
    translation = json.loads(translation_file.read_bytes())
    bodies, xdr_sources = verify_translation(translation, pretty)
    normalization = normalize_generated_functions(code / "Funs.lean")
    missing, models = install_external_models(code, EXAMPLE / "SourceModels")
    if missing:
        raise ValueError(f"unmodeled storage extraction interfaces: {missing}")
    types_text = (code / "Types.lean").read_text()
    if "| Recording : storage.FootprintMode" in types_text or "| Enforcing : storage.FootprintMode" not in types_text:
        raise ValueError("storage extraction must use the enforcing-only host configuration")
    bridge = proof / NAME / "Bridge.lean"
    shutil.copyfile(EXAMPLE / "Bridge.lean", bridge)
    build_package(argparse.Namespace(name=NAME, aeneas_library=args.aeneas_library), proof)
    target = proof / f"{NAME}.lean"
    target.write_text(f"import {NAME}.Bridge\nimport SorobanLean.ProofAudit\n\n" +
                      "".join(f"#audit_soroban_theorem {name}\n" for name in THEOREMS))
    subprocess.run(["lake", "build"], cwd=proof, check=True)

    report = {
        "scope": "normalized-host-presence-import-under-projected-inputs",
        "protocol": inventory["protocol"],
        "host_revision": revision,
        "upstream_sources_sha256": SOURCES,
        "host_dispatch_body_sha256": host_dispatch_digest,
        "instance_presence_callback_projection": instance_callback,
        "pinned_xdr_sources_sha256": xdr_sources,
        "native_bodies_sha256": bodies,
        "opaque_items": OPAQUE,
        "external_models_sha256": models,
        "generated_lean_normalization": normalization,
        "llbc_sha256": digest(llbc.read_bytes()),
        "translation_sha256": digest(translation_file.read_bytes()),
        "bridge_sha256": digest(bridge.read_bytes()),
        "checked_theorems": THEOREMS,
        "assumptions": [
            "metered map results and budget effects are supplied for the selected key",
            "storage ScVal conversion, current contract ID, and key allocation charge supply their results",
            "the current-context borrow and decoded instance map supply their results",
            "the durable storage borrow supplies the projected guard and lookup responses",
            "VmCaller is projected as an unchanged token",
            "live Rc referents, with reference-count effects abstracted",
            "diagnostic callback and non-payload HostError fields are abstracted",
        ],
        "host_boundary": "The pinned l/0 body is copied to an inherent method in the extraction archive. "
        "Only the instance map lookup is factored into an opaque typed helper. "
        "The theorem covers all three storage routes, short-circuiting and the native Bool packing. "
        "The native VM dispatcher, borrow lifecycles, and dynamic cost schedule remain separate.",
        "expiry_boundary": "The enforcing lookup reads prepared slots without decoding or checking TTL. "
        "Backend XDR admission and recording-mode snapshot hydration remain separate.",
    }
    evidence = output / "native-storage-has.json"
    evidence.write_text(json.dumps(report, indent=2) + "\n")
    print(evidence)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("host", "output", "charon", "aeneas", "aeneas-library"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    try:
        check(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native storage presence audit failed: {error}\n")


if __name__ == "__main__":
    main()
