#!/usr/bin/env python3
"""Audit the production x/2 dispatcher result and error escalation."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import textwrap
import tomllib

from extract import ROOT, build_package, digest
from extract_native_dispatch import DISPATCH_SHA256, DISPATCH_SOURCE


REVISION = "6e6c4a87f46c7fdab0c2e2be82901b1e32378223"
EXAMPLE = ROOT / "examples/native-dispatch-errors"
ENV = "soroban-env-common/env.json"
SOURCES = {
    DISPATCH_SOURCE: DISPATCH_SHA256,
    "soroban-env-host/src/host.rs": "29dab11703256fe8fa58cf1f76556540325a8ca55beec6f75b75539d0d74f44e",
    "soroban-env-host/src/host/error.rs": "6d4fa87584f3dc60588f83ac2bc359f8b89f6ca2b89b6bbfc34a32f854155faa",
    "soroban-env-host/src/events/diagnostic.rs": "a66118d5747c50c89b1c7e1fa859b6b43b91f10add59353f274b115e3a171776",
    "soroban-env-common/src/error.rs": "efd9f516f411d55dd01a22e33f3418068d82c715290382e98a5cba4f58bdc46e",
    "soroban-env-common/src/val.rs": "c236111a028b7dcde91dfc1e816ed22f5eabe94b95499d03fccf089a73b6ef8e",
    ENV: "1d923c53304031a6d77a5f1a555f6aca75f91a123eb1f82e53f8dbf0d2efe534",
    "Cargo.lock": "0a92c289e8e92833a3be8d35acc40a6dcbafab608d9c357df94151041255530f",
}
AUGMENT = "let res = host.augment_err_result(res);"
ESCALATE = """                            let escalation: HostError =
                                host.error(hosterr.error,
                                           concat!("escalating error to VM trap from failed host function call: ",
                                                   stringify!($fn_id)), &[]);
                            let trap: Trap = escalation.into();"""

COMMON_OPAQUE = ("crate::host::error::DebugInfo", "crate::events", "crate::budget")
EXTRACTION = {
    "augment": {
        "root": "augment_for_dispatch",
        "opaque": (*COMMON_OPAQUE, "crate::host"),
        "include": (
            "crate::host::{impl soroban_env_common::env::EnvBase for crate::host::Host}::augment_err_result",
            "crate::host::error", "soroban_env_common::val::Val",
            "soroban_env_common::error::Error", "soroban_env_common::num::U32Val",
        ),
    },
    "escalate": {
        "root": "escalate_for_dispatch",
        "opaque": (*COMMON_OPAQUE, "crate::host::HostImpl", "crate::host::metered_clone"),
        "include": (
            "crate::events::diagnostic::DiagnosticLevel",
            "core::convert::{impl core::convert::From<_> for _}::from",
            "core::convert::{impl core::convert::Into<_> for _}::into", "wasmi_core::trap",
        ),
    },
}
REVIEWED = {
    "augment": {
        "// Full name: soroban_env_host::vm::dispatch::augment_for_dispatch":
            "afe2722e6b8f080b425ee8dbc67d907101cefdf79dfd54c496128e54bf3dd796",
        "// Full name: soroban_env_host::host::{impl EnvBase<HostError> for Host}::augment_err_result":
            "1c8a0724d38a6f65bd2b92c19af70ee4dfad4094e9004aff2bd4d634e69df144",
        "// Full name: soroban_env_host::host::error::{Host}::maybe_get_debug_info":
            "51c451d9198e4a7fba3d727c1969fff89beefcb80f4ee96bf38815a8059c509a",
        "// Full name: soroban_env_common::val::Val":
            "96703a520b79a6fdb2dd161198e821955468a7f5a8e3e41210f573c4e9e73631",
        "pub struct soroban_env_common::error::Error {":
            "7d98d02551646b7789ebcda5e436dd34d219822b647d887af7f59116d10b215b",
        "// Full name: soroban_env_common::num::U32Val":
            "3969d34b791efcf4ab4a88dc0a5602a1c9f1ce2ededf0fc1b0abd041e67d8cca",
        "// Full name: soroban_env_host::host::error::HostError":
            "4a63a62744e5e39e9c76da04b08d66bccfe4108c054297b365a4f18bf7a36773",
    },
    "escalate": {
        "// Full name: soroban_env_host::vm::dispatch::escalate_for_dispatch":
            "b9c4b7b9031d55eac9a699dc22d03d232dbf7c71b587c3580f1db1083ec23698",
        "// Full name: soroban_env_host::host::error::{impl ErrorHandler for Host}::error":
            "76161fa019fe3b7fbf45087d2006c78b60b3a82ee99c85ad1dd75eb5865d61a0",
        "// Full name: soroban_env_host::host::error::{impl From<T> for soroban_env_host::host::error::HostError}::from":
            "15911e9eea474bd42e594f4e83b74ce316ba93aa3b41bb23c2509f5053d50209",
        "// Full name: soroban_env_host::host::{Host}::with_debug_mode":
            "c03fb43f9c6cb20e6bb9ed17679f6bcd7b4cfc7074c79f6363ed24d8240e7abe",
        "// Full name: soroban_env_host::host::{Host}::with_debug_mode_allowing_new_objects":
            "164e622c2caede5409fb44fccf50fad1d38fc285efa49cea67e486cadf788372",
        "// Full name: soroban_env_host::host::error::{impl TryBorrowOrErr<T> for RefCell<T>}::try_borrow_or_err":
            "fd14cdf099caaae1c8087145b78fa43bdc56c99b34e15d7b740a12137839183b",
        "// Full name: core::convert::{impl From<T> for T}::from":
            "99646a82731d120ee33f163d93663a1a3dd6415d87191c5565c97258ef4d6a76",
        "// Full name: core::convert::{impl Into<U> for T}::into":
            "c9880ed312ae57ed9396c6bf907b2058ea2245af400fb133627569938e0f92b9",
        "// Full name: wasmi_core::trap::{Trap}::with_reason":
            "a8ab18653611f32915eec775779ebe5917c41a0c2988442faa3bb17485a62e77",
        "// Full name: wasmi_core::trap::{impl From<E> for Trap}::from":
            "92f81f2ce1fa442c28e608e31bc6b09ab3c06109af6b0c7daf783e486f025991",
        "pub enum DiagnosticLevel {":
            "f38c3cbe13475c63e2cf31f3543701545b4ef318db791d3c08ec1cc0bea8744d",
    },
}
THEOREMS = [
    "NativeDispatchErrors.augment_preserves_result",
    "NativeDispatchErrors.escalate_preserves_error",
    "NativeDispatchErrors.escalate_preserves_error_on_borrow_failure",
    "NativeDispatchErrors.augment_then_escalate_preserves_type_code",
]


def archive(host, source):
    source.mkdir(parents=True)
    with tempfile.TemporaryFile() as tar_file:
        subprocess.run(["git", "-C", host, "archive", REVISION], stdout=tar_file, check=True)
        tar_file.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", source], stdin=tar_file, check=True)
    for name, sha in SOURCES.items():
        if digest(source / name) != sha:
            raise ValueError(f"unexpected pinned host source: {name}")
    package = next(p for p in tomllib.loads((source / "Cargo.lock").read_text())["package"]
                   if p["name"] == "wasmi_core")
    modules = json.loads((source / ENV).read_text())["modules"]
    functions = [f for m in modules if m["export"] == "x" for f in m["functions"] if f["export"] == "2"]
    if len(functions) != 1 or (functions[0]["name"], functions[0]["args"], functions[0]["return"]) != (
            "get_ledger_version", [], "U32Val"):
        raise ValueError("the pinned x/2 signature changed")
    entry = source / DISPATCH_SOURCE
    dispatch = entry.read_text()
    if dispatch.count(AUGMENT) != 1 or dispatch.count(ESCALATE) != 1:
        raise ValueError("the pinned dispatcher fragments changed")
    # Rename the isolated receiver to avoid shadowing Lean's generated `host` namespace.
    augment = AUGMENT.replace("host.", "receiver.")
    escalate = textwrap.indent(textwrap.dedent(ESCALATE).replace("$fn_id", functions[0]["name"]), "    ")
    entry.write_text(dispatch + f"""
#[allow(dead_code)]
pub(crate) fn augment_for_dispatch(receiver: &Host, res: Result<U32Val, HostError>) -> Result<U32Val, HostError> {{
    {augment}
    res
}}

#[allow(dead_code)]
pub(crate) fn escalate_for_dispatch(host: &Host, hosterr: HostError) -> Trap {{
{escalate}
    trap
}}
""")
    return digest(entry), package


def check_extraction(charon, source, output, name):
    spec = EXTRACTION[name]
    llbc = output / f"{name}.llbc"
    command = [charon, "cargo", "--preset=aeneas", "--sysroot", "default", "--dest-file", llbc,
               "--start-from", f"crate::vm::dispatch::{spec['root']}"]
    for flag in ("opaque", "include"):
        for item in spec[flag]:
            command.extend((f"--{flag}", item))
    command.extend(("--", "-p", "soroban-env-host", "--lib", "--locked"))
    with (output / f"{name}-charon.log").open("w") as log:
        subprocess.run(command, cwd=source, env={**os.environ, "GIT_REVISION": REVISION},
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    if json.loads(llbc.read_bytes())["has_errors"]:
        raise ValueError(f"Charon reported errors in the {name} LLBC")
    pretty = subprocess.check_output(
        [charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc], text=True,
    )
    if name == "escalate" and ('"escalating error to VM trap from failed host function call: get_ledger_version"'
                               not in pretty):
        raise ValueError("unexpected escalation diagnostic message")
    (output / f"{name}.llbc.txt").write_text(pretty)
    for key, sha in REVIEWED[name].items():
        marker = key + "\n"
        _, _, rest = pretty.partition(marker)
        body, closing, _ = rest.partition("\n}\n")
        if pretty.count(marker) != 1 or not closing or hashlib.sha256((marker + body + closing).encode()).hexdigest() != sha:
            raise ValueError(f"reviewed {name} LLBC drifted: {key}")
    return llbc


def translate(aeneas, llbc, destination, log_path, required):
    destination.mkdir(parents=True)
    with log_path.open("w") as log:
        return subprocess.run(
            [aeneas, "-backend", "lean", "-dest", destination, "-split-files", "-abort-on-error", llbc],
            stdout=log, stderr=subprocess.STDOUT, check=required,
        ).returncode


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    source = output / "source"
    projection, wasmi_core = archive(args.host.resolve(), source)
    charon = args.charon.resolve()
    aeneas = args.aeneas.resolve()
    augment = check_extraction(charon, source, output, "augment")
    escalate = check_extraction(charon, source, output, "escalate")
    proof = output / "proof"
    generated = proof / "Augment"
    translate(aeneas, augment, generated, output / "augment-aeneas.log", required=True)
    templates = {p.name for p in generated.glob("*_Template.lean")}
    if templates != {"TypesExternal_Template.lean"}:
        raise ValueError("the translated augmentation gained external definitions")
    generated_hashes = {p.name: digest(p) for p in sorted(generated.glob("*.lean"))}
    direct = translate(aeneas, escalate, output / "direct-escalate", output / "escalate-aeneas.log", required=False)
    external_types = EXAMPLE / "TypesExternal.lean"
    bridge = EXAMPLE / "Bridge.lean"
    shutil.copyfile(external_types, generated / external_types.name)
    shutil.copyfile(bridge, proof / "Augment.lean")
    audit = [line.removeprefix("#audit_soroban_theorem ") for line in bridge.read_text().splitlines()
             if line.startswith("#audit_soroban_theorem ")]
    if audit != THEOREMS:
        raise ValueError("the augmentation and escalation proof audits changed")
    build_package(argparse.Namespace(name="Augment", aeneas_library=args.aeneas_library), proof)
    subprocess.run(["lake", "build"], cwd=proof, check=True)
    report = {
        "scope": "production-x2-result-augmentation-and-error-payload",
        "host_revision": REVISION,
        "import": ["x", "2"],
        "sources_sha256": SOURCES,
        "projection_sha256": projection,
        "wasmi_core_lock": wasmi_core,
        "reviewed_bodies_sha256": REVIEWED,
        "llbc_sha256": {p.name: digest(p) for p in (augment, escalate)},
        "charon_sha256": digest(charon),
        "aeneas_sha256": digest(aeneas),
        "generated_lean_sha256": generated_hashes,
        "external_types_sha256": digest(external_types),
        "proof_sha256": digest(bridge),
        "checked_theorems": THEOREMS,
        "direct_escalation_aeneas_exit_status": direct,
        "escalation_assumptions": [
            "live Host Rc referent and observed diagnostic RefCell read",
            "normal Rust return and closure drop",
            "Wasmi trait-object host-error box preserves its payload",
        ],
    }
    destination = output / "native-dispatch-errors.json"
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(destination)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("host", "output", "charon", "aeneas", "aeneas-library"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    try:
        check(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native dispatch error check failed: {error}\n")


if __name__ == "__main__":
    main()
