#!/usr/bin/env python3
"""Extract and audit the pinned nullary U32 ledger dispatcher control flow."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import textwrap

from extract_native_dispatch import DISPATCH_SHA256, DISPATCH_SOURCE, GETTERS, REFILL_HELPER, ROOT, without_tracing
from extract import digest, executable, scope_generated_discriminants


NAME = "NativeDispatchControl"
EXAMPLE = ROOT / "examples/native-dispatch-control"
ARM = "vm::dispatch::ledger_proof"
WRAPPERS = {getter: theorem.removesuffix("_metered") for getter, (_, theorem) in GETTERS.items()}
OPERATIONS = (
    "clone_dispatch_host", "settle_dispatch_fuel", "charge_dispatch_host", "augment_dispatch_result",
    "validate_dispatch_result", "marshal_dispatch_result", "bad_dispatch_signature",
    "escalate_dispatch_error", "refill_ledger_dispatch", *(f"invoke_{getter}" for getter in WRAPPERS),
)
EXTERNAL_TYPES = {
    "soroban_env_common::num::U32Val", "soroban_env_host::host::error::HostError",
    "soroban_env_host::host::Host", "soroban_wasmi::func::caller::Caller",
    "soroban_wasmi::externref::ExternRef", "soroban_wasmi::func::funcref::FuncRef",
    "wasmi_core::nan_preserving_float::F32", "wasmi_core::nan_preserving_float::F64",
    "wasmi_core::trap::Trap",
}
THEOREMS = (
    *(f"{NAME}.{theorem}" for theorem in WRAPPERS.values()),
    *(f"{NAME}.{theorem}" for theorem in (
        "version_metered", "version_charge_trap", "version_refills_charge_receipt",
        "version_refills_available_budget",
    )),
    "SorobanLean.Host.ImportDispatch.run_nullary_untraced",
)


def replace_once(source: str, old: str, new: str) -> str:
    if source.count(old) != 1:
        raise ValueError(f"cannot isolate dispatcher fragment: {old}")
    return source.replace(old, new)


def specialize(original: bytes) -> bytes:
    normalized = without_tracing(original).decode()
    start = "                    let _span = tracy_span!(core::stringify!($fn_id));\n"
    end = "\n                }\n            )*"
    if normalized.count(start) != 1:
        raise ValueError("cannot isolate the dispatcher arm")
    _, _, arm = normalized.partition(start)
    body, delimiter, _ = arm.partition(end)
    if not delimiter:
        raise ValueError("cannot isolate the end of the dispatcher arm")
    body = textwrap.dedent(start + body)
    for old, new in (
        ("$( host.check_protocol_version_lower_bound($min_proto)?; )?\n", ""),
        ("$( host.check_protocol_version_upper_bound($max_proto)?; )?\n", ""),
        ("caller.data().clone()", "clone_dispatch_host(&caller)"),
        ("FuelRefillable::return_fuel_to_host(&mut caller, &host).map_err(|he| Trap::from(he))?",
         "settle_dispatch_fuel(&mut caller, &host)?"),
        ("host.charge_budget(ContractCostType::DispatchHostFunction, None)?",
         "charge_dispatch_host(&mut caller, &host)?"),
        ("host.$fn_id(&mut vmcaller, $(<$type>::check_env_arg(<$type>::try_marshal_from_relative_value("
         "Value::I64($arg), &host)?, &host)?),*)", "invoke_$fn_id(&host, &mut vmcaller)"),
        ("host.augment_err_result(res)", "augment_dispatch_result(&host, res)"),
        ("ok.check_env_arg(&host)?", "validate_dispatch_result(ok, &host)?"),
        ("ok.marshal_relative_from_self(&host)?", "marshal_dispatch_result(ok, &host)?"),
        ("BadSignature.into()", "bad_dispatch_signature()"),
        ('''let escalation: HostError =
            host.error(hosterr.error,
                       concat!("escalating error to VM trap from failed host function call: ",
                               stringify!($fn_id)), &[]);
        let trap: Trap = escalation.into();''',
         '''let trap = escalate_dispatch_error(&host, hosterr, concat!(
          "escalating error to VM trap from failed host function call: ", stringify!($fn_id)));'''),
    ):
        body = replace_once(body, old, new)
    helpers = (EXAMPLE / "helpers.rs").read_bytes() + REFILL_HELPER
    wrappers = []
    for getter in WRAPPERS:
        wrapper = textwrap.indent(body.replace("$fn_id", getter), "    ")
        if "$" in wrapper:
            raise ValueError(f"unexpanded macro reference in {getter}")
        wrappers.append(f"""
fn invoke_{getter}(host: &Host, vmcaller: &mut VmCaller<Host>) -> Result<U32Val, HostError> {{
    host.{getter}(vmcaller)
}}
pub(crate) fn {getter}(mut caller: wasmi::Caller<Host>) -> Result<(i64,), Trap> {{
{wrapper}
}}
""")
    return original + helpers + "".join(wrappers).encode() + b"}\n"


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
    targets = {target["id"]: target for target in inventory["targets"]}
    for getter, (field, _) in GETTERS.items():
        target = targets[f"host:{getter}"]
        fields = ("import", "parameters", "result", "min_protocol", "max_protocol", "eligible")
        if tuple(target[field] for field in fields) != (["x", field], [], "U32Val", None, None, True):
            raise ValueError(f"the pinned nullary U32 signature changed for {getter}")

    revision = inventory["host_revision"]
    source = output / "source"
    source.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "-C", str(args.host.resolve()), "archive", revision], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", str(source)], stdin=archive, check=True)
    entry = source / DISPATCH_SOURCE
    projected = specialize(entry.read_bytes())
    entry.write_bytes(projected)
    projected_hash = sha256(projected).hexdigest()

    proof = output / "proof"
    command = [
        sys.executable, str(ROOT / "scripts/extract.py"), "--manifest", str(source / "Cargo.toml"),
        "--output", str(proof), "--name", NAME,
        "--cargo-arg=-p", "--cargo-arg=soroban-env-host", "--cargo-arg=--lib", "--cargo-arg=--locked",
        "--external-models", str(EXAMPLE / "SourceModels"), "--bridge", str(EXAMPLE / "Bridge.lean"),
        "--include-rust", "soroban_wasmi::value::Value", "--opaque", "crate::host", "--opaque", "wasmi",
    ]
    for getter in WRAPPERS:
        command.extend(("--root", f"crate::{ARM}::{getter}"))
    for operation in OPERATIONS:
        command.extend(("--opaque", f"crate::{ARM}::{operation}"))
    for option in ("charon", "aeneas", "aeneas_library"):
        if (value := getattr(args, option)) is not None:
            command.extend((f"--{option.replace('_', '-')}", str(value.resolve())))
    subprocess.run(command, env={**os.environ, "GIT_REVISION": revision}, check=True)

    extraction_path = proof / "extraction.json"
    extraction = json.loads(extraction_path.read_bytes())
    translation_path = proof / "translation.json"
    translation = json.loads(translation_path.read_bytes())
    # The host state model uses ordinary Lean imports. Ask Aeneas to emit that
    # form from the same LLBC before checking the generated source and bridge.
    llbc = proof / "contract.llbc"
    aeneas = executable(args.aeneas, "aeneas")
    if digest(llbc) != extraction["llbc_sha256"] or digest(Path(aeneas)) != extraction["aeneas_sha256"]:
        raise ValueError("the dispatcher LLBC or Aeneas binary changed")
    subprocess.run([
        aeneas, "-backend", "lean", "-dest", str(proof), "-subdir", f"{NAME}/Code",
        "-namespace", f"{NAME}.Code", "-split-files", "-emit-json", "-abort-on-error",
        "-use-lean-modules", "false", str(llbc),
    ], cwd=source, check=True)
    if json.loads(translation_path.read_bytes()) != translation:
        raise ValueError("the ordinary Lean translation changed the dispatcher interfaces")
    transparent = {
        item["rust_name"] for item in translation["functions"]
        if item["is_local"] and not item["is_opaque"] and item.get("source", {}).get("file") == DISPATCH_SOURCE
    }
    if transparent != {f"soroban_env_host::{ARM}::{getter}" for getter in WRAPPERS}:
        raise ValueError("the translated dispatcher roots changed")
    opaque = {item["rust_name"] for item in translation["functions"] if item["is_opaque"]}
    if opaque != {f"soroban_env_host::{ARM}::{name}" for name in OPERATIONS}:
        raise ValueError("the dispatcher operation interfaces changed")
    types = {item["rust_name"] for item in translation["types"] if item["lean_file"].endswith("External_Template.lean")}
    if types != EXTERNAL_TYPES:
        raise ValueError("the dispatcher external type interfaces changed")
    if (extraction["missing_external_models"]
            or extraction["translated_local_sources_sha256"].get(DISPATCH_SOURCE) != projected_hash):
        raise ValueError("the extraction did not supply the expected dispatcher proof inputs")
    discriminants = scope_generated_discriminants(proof / NAME / "Code/Types.lean", f"{NAME}.Code")
    package = proof / f"{NAME}.lean"
    with package.open("a") as imports:
        imports.write("".join(f"#audit_soroban_theorem {theorem}\n" for theorem in THEOREMS))
    subprocess.run(["lake", "build"], cwd=proof, check=True)
    extraction.update(
        generated_functions_sha256=digest(proof / NAME / "Code/Funs.lean"),
        translation_sha256=digest(translation_path),
        aeneas_use_lean_modules=False,
        discriminant_scoping=discriminants,
        requested_theorems=list(THEOREMS),
        checked_theorems=list(THEOREMS),
        lean_build_checked=True,
    )
    extraction_path.write_text(json.dumps(extraction, indent=2) + "\n")
    extracted = extraction_path.read_bytes()

    report = {
        "scope": "extracted-dispatch-control-and-metered-caller-state",
        "protocol": inventory["protocol"],
        "host_revision": revision,
        "dispatch_source": DISPATCH_SOURCE,
        "upstream_sha256": DISPATCH_SHA256,
        "projection_sha256": projected_hash,
        "imports": {f"x/{field}": f"{NAME}.{WRAPPERS[getter]}" for getter, (field, _) in GETTERS.items()},
        "operation_interfaces": sorted(opaque),
        "type_interfaces": sorted(types),
        "boundaries": [
            "nullary U32 imports with no protocol bound and with tracing disabled",
            "the caller state projects the shared budget, Wasmi fuel and ledger context",
            "adapted charge relies on the caller and cloned Host denoting the same live budget",
            "operation receipts, diagnostics and runtime trap mapping are external interfaces",
        ],
        "extraction": {"file": "proof/extraction.json", "sha256": sha256(extracted).hexdigest()},
    }
    destination = output / "native-dispatch-control.json"
    destination.write_text(json.dumps(report, indent=2) + "\n")
    print(destination)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True, help="checkout with the pinned host commit")
    parser.add_argument("--output", type=Path, required=True, help="empty evidence directory")
    parser.add_argument("--charon", type=Path)
    parser.add_argument("--aeneas", type=Path)
    parser.add_argument("--aeneas-library", type=Path)
    try:
        check(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native dispatch control audit failed: {error}\n")


if __name__ == "__main__":
    main()
