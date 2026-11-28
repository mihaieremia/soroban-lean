#!/usr/bin/env python3
"""Audit Protocol 30 InvokeContract admission through direct Wasm frame entry."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from extract import executable
from test_native_auth_rollback import check_frame_evidence
from test_native_budget import digest
from test_native_frame_rollback import HOST_SOURCES, STD_SOURCES as FRAME_STD_SOURCES
from test_native_refcell_effects import CHARON_VERSION, RUST_TOOLCHAIN


ROOT = Path(__file__).resolve().parents[1]
FRAME = "soroban-env-host/src/host/frame.rs"
STD_SOURCES = {
    "alloc/src/vec/mod.rs": FRAME_STD_SOURCES["alloc/src/vec/mod.rs"],
    "core/src/num/uint_macros.rs": "b2a9c6a570a44e56955c60ca0c5007f7318e27286e53d3b9180bb34c8064e506",
}
WRAPPER = b"""
#[allow(dead_code)]
pub(crate) fn native_invoke_frame_entry_probe(
    host: &Host, request: crate::xdr::InvokeContractArgs,
) -> Result<ScVal, HostError> {
    host.invoke_function(HostFunction::InvokeContract(request))
}
"""
MODULE = "soroban_env_host::host::frame"
HOST = MODULE + "::{Host}"
INVOKE = HOST + "::invoke_function_and_return_val"
WASM_CALL = HOST + "::call_contract_fn"
INVOKE_BODY = f"{INVOKE}::{{impl FnOnce<()> for {INVOKE}::{{closure}}<'_0, '_1, '_2, '_3>}}::call_once"
WASM_BODY = f"{WASM_CALL}::{{impl FnOnce<()> for {WASM_CALL}::{{closure#1}}<'_0, '_1, '_2, '_3, '_4>}}::call_once"
REVIEWED_DECLARATIONS = {
    MODULE + "::native_invoke_frame_entry_probe": "9e41823ff0c6575826a15fee1bc8a8c937345506d7a8c7074f5dbf61852d3391",
    HOST + "::invoke_function": "380b02a7cccba11307eb5cd9942db5d7d5eacdcd167da02517e5b8a94ba10039",
    INVOKE: "b59a841081b7436cbf752c162603c9c45864e4d7af0cf460d84b1ad23c99e474",
    HOST + "::call_n_internal": "c609a03edcee9ead4e20429a74b10d1543dec81c393386d11877e78d6b9aa4f4",
    WASM_CALL: "3f4ba906b8b70407a395eb8ffa16fc6ce00a3d728ec45374c4516ea217fe31cd",
    HOST + "::current_frame_linear_mem_charged": "dc47f052b845b80e997ee29f34c15046ce2432f59b3b02b2272e7c10e0ab7b2f",
    HOST + "::reclaim_frame_linear_mem_since": "2a83b0b6b03edb7b0bbd4f0366813875a9c77bc162e8b202a87708c4eeddca42",
    HOST + "::with_frame": "a629cc37d73ea5dbaea8687fb5dbec840fb092a8c5921b7598dfbabc4b1d58a5",
    MODULE + "::{Frame}::contract_id": "058e445018d753477588b42a4854cb7e85f47ee2ef19bf569c4000c19702f165",
    MODULE + "::{CallParams}::default_external_call": "d13787926f66533b6878436300a5e4258b8f72d743c9a92d050965abe53a9df5",
    MODULE + "::Frame": "63ce1416b6accb4a9edd1725bd6bd516df5afcd4db837f270195a57016ba946b",
    MODULE + "::Context": "7788a159e02cc14f6598cd0216b3570e51d12819fead29e5958f95eb7fe98329",
    MODULE + "::ContractReentryMode": "336c17d67ce829d1c36fa6406f679a3b4aafb946fbe0251c6423d45f077254a6",
    MODULE + "::CallParams": "1e3ee8965b2fa49e4df924c120babc98ea8220c64f4debba20accd815d538250",
    INVOKE_BODY: "6161661164e02005a17d7dfc3092ef7bc28e1c4b89dc3f048d59ac6fce4de2c3",
    WASM_BODY: "800cf2b737cb37032b99e093bc14b78f14564661b4f5e7d513bd585f6c60addb",
}
THEOREMS = [f"NativeInvokeFrameEntry.{name}" for name in (
    "invalid_address_stops", "reserved_name_stops", "live_contract_stops", "outer_host_frame_admits",
    "direct_wasm_enters_frame", "admitted_invoke_routes_raw", "outer_frame_error_skips_encode",
    "invalid_address_routes_to_rollback", "wasm_error_routes_to_outer_rollback",
)]


def audit_declarations(text):
    for name, expected in REVIEWED_DECLARATIONS.items():
        candidates = (f"\n// Full name: {name}\n", f"\nfn {name}<", f"\npub fn {name}<")
        marker = next((candidate for candidate in candidates if candidate in text), None)
        if marker is None:
            raise ValueError(f"reviewed LLBC declaration absent: {name}")
        _, header, tail = text.partition(marker)
        body, close, _ = tail.partition("\n}\n")
        if not close or text.count(marker) != 1:
            raise ValueError(f"reviewed LLBC declaration incomplete or ambiguous: {name}")
        if digest((header.lstrip("\n") + body + close).encode()) != expected:
            raise ValueError(f"reviewed LLBC declaration changed: {name}")


def archive_host(checkout, revision, directory):
    directory.mkdir(parents=True)
    with tempfile.TemporaryFile() as archive:
        subprocess.run(["git", "-C", checkout, "archive", revision], stdout=archive, check=True)
        archive.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", directory], stdin=archive, check=True)
    frame = directory / FRAME
    if digest(frame.read_bytes()) != HOST_SOURCES[FRAME]:
        raise ValueError(f"pinned host source changed: {FRAME}")
    with frame.open("ab") as entry:
        entry.write(b"\n" + WRAPPER)


def check_lean(proof, frame_source, reuse):
    project = reuse.resolve() if reuse else ROOT
    if reuse:
        sources = ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "SorobanLean.lean")
        sources = [*sources, *(path.relative_to(ROOT) for path in (ROOT / "SorobanLean").rglob("*.lean"))]
        for source in sources:
            if digest((project / source).read_bytes()) != digest((ROOT / source).read_bytes()):
                raise ValueError(f"reused Lean project source differs: {source}")
    proof.mkdir()
    frame = proof / "NativeFrameRollback.lean"
    bridge = proof / "InvokeEntry.lean"
    shutil.copyfile(frame_source, frame)
    shutil.copyfile(ROOT / "examples/native-invoke-frame-entry/InvokeEntry.lean", bridge)
    audits = [line.split()[1] for line in bridge.read_text().splitlines()
              if line.startswith("#audit_soroban_theorem ")]
    if audits != THEOREMS:
        raise ValueError("InvokeContract entry proof audits changed")
    subprocess.run(["lake", "build", "SorobanLean.ProofAudit"], cwd=project, check=True)
    env = {**os.environ, "LEAN_PATH": str(proof)}
    for module in (frame, bridge):
        subprocess.run([
            "lake", "env", "lean", f"--root={proof}", "-o", module.with_suffix(".olean"), module,
        ], cwd=project, env=env, check=True)
    return bridge, audits


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_bytes())
    revision = inventory["host_revision"]
    frame_report, frame_source = check_frame_evidence(args.frame_evidence.resolve(), inventory)
    charon = executable(args.charon, "charon")
    for command, expected in (("version", CHARON_VERSION), ("toolchain-version", RUST_TOOLCHAIN)):
        if subprocess.check_output([charon, command], text=True).strip() != expected:
            raise ValueError(f"unexpected Charon {command}, expected {expected}")
    sysroot = Path(subprocess.check_output([charon, "toolchain-path"], text=True).strip())
    for source, expected in STD_SOURCES.items():
        if digest((sysroot / "lib/rustlib/src/rust/library" / source).read_bytes()) != expected:
            raise ValueError(f"pinned Rust std source changed: {source}")

    source = output / "source"
    archive_host(args.host.resolve(), revision, source)
    llbc = output / "entry.llbc"
    wrapper = "crate::host::frame::native_invoke_frame_entry_probe"
    includes = (
        wrapper, "crate::host::frame::_::invoke_function", "crate::host::frame::_::invoke_function_and_return_val",
        "crate::host::frame::_::default_external_call", "crate::host::frame::_::call_n_internal",
        "crate::host::frame::_::call_contract_fn", "crate::host::frame::_::current_frame_linear_mem_charged",
        "crate::host::frame::_::reclaim_frame_linear_mem_since", "crate::host::frame::_::contract_id",
        "crate::host::frame::_::with_frame", "crate::host::frame::CallParams", "crate::host::frame::Context",
        "crate::host::frame::Frame", "crate::host::frame::ContractReentryMode", "crate::vm::Vm",
    )
    command = [
        charon, "cargo", "--precise-drops", "--sysroot", "default", "--dest-file", llbc,
        "--start-from", wrapper, "--opaque", "crate",
    ]
    for item in includes:
        command.extend(("--include", item))
    with (output / "extraction.log").open("w") as log:
        subprocess.run([*command, "--", "-p", "soroban-env-host", "--lib", "--locked"],
                       cwd=source, env={**os.environ, "GIT_REVISION": revision},
                       stdout=log, stderr=subprocess.STDOUT, check=True)
    extraction = json.loads(llbc.read_bytes())
    if extraction["has_errors"]:
        raise ValueError("Charon recorded extraction errors")
    pretty = subprocess.check_output([
        charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc,
    ])
    (output / "entry.llbc.txt").write_bytes(pretty)
    audit_declarations(pretty.decode())
    bridge, audits = check_lean(output / "proof", frame_source, args.reuse_lean_project)

    report = output / "native-invoke-frame-entry.json"
    report.write_text(json.dumps({
        "scope": "reviewed-pinned-llbc-InvokeContract-external-admission-through-direct-wasm-frame",
        "host_revision": revision,
        "protocol": inventory["protocol"],
        "rust_toolchain": RUST_TOOLCHAIN,
        "charon_version": CHARON_VERSION,
        "targets": sorted(target["key"] for target in extraction["translated"]["target_information"]),
        "host_source_sha256": {FRAME: HOST_SOURCES[FRAME]},
        "std_sources_sha256": STD_SOURCES,
        "reviewed_declarations_sha256": REVIEWED_DECLARATIONS,
        "llbc_sha256": digest(llbc.read_bytes()),
        "pretty_llbc_sha256": digest(pretty),
        "frame_report_sha256": digest(frame_report.read_bytes()),
        "proof_source_sha256": digest(bridge.read_bytes()),
        "checked_theorems": audits,
        "boundaries": [
            "External InvokeContract with direct Wasm executable, in the production configuration.",
            "Symbol and Val conversions, context-ID scan inputs, instance retrieval, and VM construction enter as projected interfaces.",
            "Frame runners supply admission, savepoint capture, lifecycle, and guest effects.",
            "Memory handoff projects standard Vec and saturating u64 subtraction with caller borrows supplied.",
            "Diagnostic side effects and the ExternalRef and StellarAsset branches are outside this projection.",
        ],
    }, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True, help="checkout containing the pinned host revision")
    parser.add_argument("--frame-evidence", type=Path, required=True, help="checked frame rollback evidence directory")
    parser.add_argument("--charon", type=Path, help="pinned Charon binary")
    parser.add_argument("--reuse-lean-project", type=Path, help="local Lean project with byte-identical sources")
    parser.add_argument("--output", type=Path, required=True, help="empty evidence directory")
    try:
        check(parser.parse_args())
    except (OSError, KeyError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native InvokeContract frame entry audit failed: {error}\n")
