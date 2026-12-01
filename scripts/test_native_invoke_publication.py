#!/usr/bin/env python3
"""Check the pinned InvokeContract result-publication boundary."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from extract import ROOT, digest, scope_generated_discriminants
from test_native_linker_x2 import packages
from test_native_refcell_effects import CHARON_VERSION, RUST_TOOLCHAIN
from test_native_wasmi_dispatch import require
from test_native_wasmi_integer import verify_lock


NAME = "NativeInvokePublication"
EXAMPLE = ROOT / "examples/native-invoke-publication"
ENTRY = "soroban-env-host/src/e2e_invoke.rs"
SOURCES = {
    ENTRY: "3ae8d07e58e898ec8144c5127bc3435427d45591fd72c04ca6fe747f66ea0de4",
    "soroban-env-host/src/host.rs": "29dab11703256fe8fa58cf1f76556540325a8ca55beec6f75b75539d0d74f44e",
    "soroban-env-host/src/host/metered_xdr.rs": "22e70db0f290b025fb1e992b230564210a7b315c9ea7dca1e3e28609c64b7a52",
}
RESULT_SOURCE = "core/src/result.rs"
RESULT_HASH = "7f23a9f38da4fc06aaee76066e468d51d4da279f2325f44a8335186420f9ee6c"
THEOREMS = [f"{NAME}.{theorem}" for theorem in (
    "publication_matches", "returned_host_failure_empty", "return_encoding_failure_empty",
    "completed_success_publishes", "finalization_errors_are_outer", "publication_errors_are_outer",
    "fresh_durable_write_matches",
)]
NATIVE = [
    "commit return=u32:42 footprint_changes=3 data_write=u32:42 published_events=1",
    "reject inner_error=contract:55 footprint_changes=0 published_events=0 failed_event_in_diagnostics=true",
]


def archive(args, revision, output):
    output.mkdir(parents=True)
    with tempfile.TemporaryFile() as stream:
        subprocess.run(["git", "-C", args.host, "archive", revision], stdout=stream, check=True)
        stream.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", output], stdin=stream, check=True)
    for file, expected in SOURCES.items():
        if digest(output / file) != expected:
            raise ValueError(f"unexpected pinned host source: {file}")


def replace_once(source, old, new):
    if source.count(old) != 1:
        raise ValueError(f"the pinned publication statement changed: {old}")
    return source.replace(old, new)


def project_ledger_row(entry, spans):
    source = entry.partition("fn get_ledger_changes<")[2].partition("\n}\n")[0]
    original = source.partition("        let Some(maybe_new_entry_with_live_until_ledger) =")[2]
    original = "        let Some(maybe_new_entry_with_live_until_ledger) =" + original
    require(source, ENTRY, "changes.push(entry_change);", spans)
    require(entry, ENTRY, """fn storage_internal_error() -> HostError {
    HostError::from(Error::from_type_and_code(
        ScErrorType::Storage,
        ScErrorCode::InternalError,
    ))
}""", spans)
    row = original.partition("        changes.push(entry_change);")[0]
    row = replace_once(row, "storage.map.get::<LedgerKey>(key, budget)?", "lookup?")
    row = replace_once(row, "continue;", "return Ok(None);")
    row = replace_once(row, "LedgerEntryChange::default()", """LedgerEntryChange {
            read_only: false, encoded_key: 0, old_entry_size_bytes_for_rent: 0,
            encoded_new_value: None, new_entry_size_bytes_for_rent: 0, ttl_change: None,
        }""")
    row = replace_once(row, "metered_write_xdr(budget, key, &mut entry_change.encoded_key)?;",
                       "entry_change.encoded_key = encode_key?;")
    row = replace_once(row, "let durability = get_key_durability(key);", "")
    row = replace_once(row, "sha256_hash_from_bytes(entry_change.encoded_key.as_slice(), budget)?",
                       "hash_key?")
    row = replace_once(row, "entry_type: key.discriminant(),", "entry_type,")
    row = replace_once(row, "init_source.get_live_until_ledger(key, budget)?", "old_ttl?")
    if row.count(".ok_or_else(storage_internal_error)?") != 3:
        raise ValueError("the pinned ledger TTL checks changed")
    row = re.sub(r"(\w+)\.ok_or_else\(storage_internal_error\)\?", r"require_ttl(\1)?", row)
    row = replace_once(row, "#[cfg(any(test, feature = \"recording_mode\"))]", "")
    row = replace_once(row, "if ttl_change.old_live_until_ledger < current_ledger_seq {",
                       "if recording && ttl_change.old_live_until_ledger < current_ledger_seq {")
    row = replace_once(row, "entry.decoded(budget)?", "decode_entry?")
    row = replace_once(row, "if let Some((entry, _)) = maybe_new_entry_with_live_until_ledger {",
                       "if maybe_new_entry_with_live_until_ledger.is_some() {")
    row = replace_once(row, "let entry = decode_entry?;", "decode_entry?;")
    row = replace_once(row, "let mut entry_buf = vec![];\n"
                       "                    metered_write_xdr(budget, entry.as_ref(), &mut entry_buf)?;",
                       "let entry_buf = encode_entry?;")
    row = replace_once(row, """entry_size_for_rent(
                        budget,
                        &entry,
                        saturating_usize_to_u32(entry_buf.len()),
                    )?""", "rent_size?")
    row = replace_once(row, "&restored_keys", "restored_keys")
    row = replace_once(row, "restored_keys.contains_key::<LedgerKey>(key, budget)?", "restored_keys?")
    row = replace_once(row, "if let Some((_, maybe_new_live_until_ledger)) = maybe_new_entry_with_live_until_ledger {",
                       "if let Some(maybe_new_live_until_ledger) = maybe_new_entry_with_live_until_ledger {")
    row = replace_once(row, "maybe_new_entry_with_live_until_ledger.is_some()",
                       "matches!(maybe_new_entry_with_live_until_ledger, Some(_))")
    if row.count("max(") != 2:
        raise ValueError("the pinned ledger TTL clamps changed")
    row = row.replace("max(", "larger(")
    header = """
pub enum AccessType { ReadOnly, ReadWrite }
pub struct LedgerEntryLiveUntilChange {
    pub key_hash: u64,
    pub entry_type: u32,
    pub durability: u32,
    pub old_live_until_ledger: u32,
    pub new_live_until_ledger: u32,
}
pub struct LedgerEntryChange {
    pub read_only: bool,
    pub encoded_key: u64,
    pub old_entry_size_bytes_for_rent: u32,
    pub encoded_new_value: Option<u64>,
    pub new_entry_size_bytes_for_rent: u32,
    pub ttl_change: Option<LedgerEntryLiveUntilChange>,
}
// Error discriminant and code in the projection's two-word representation.
fn storage_internal_error() -> u64 { 0x3_0000_0007 }
fn require_ttl(value: Option<u32>) -> Result<u32, u64> {
    match value { Some(value) => Ok(value), None => Err(storage_internal_error()) }
}
fn larger(lhs: u32, rhs: u32) -> u32 { if lhs < rhs { rhs } else { lhs } }

pub fn ledger_row(
    access_type: AccessType, lookup: Result<Option<Option<Option<u32>>>, u64>,
    encode_key: Result<u64, u64>, durability: Option<u32>, entry_type: u32,
    hash_key: Result<u64, u64>, old_ttl: Result<Option<Option<u32>>, u64>,
    initial_entry_size_for_rent: Option<u32>, decode_entry: Result<(), u64>,
    encode_entry: Result<u64, u64>, rent_size: Result<u32, u64>,
    restored_keys: Option<Result<bool, u64>>, min_live_until_ledger: u32,
    recording: bool, current_ledger_seq: u32,
) -> Result<Option<LedgerEntryChange>, u64> {
"""
    return header + row + "    Ok(Some(entry_change))\n}\n", original


def project(args, source):
    sysroot = Path(subprocess.check_output([args.charon, "toolchain-path"], text=True).strip())
    result = sysroot / "lib/rustlib/src/rust/library" / RESULT_SOURCE
    if digest(result) != RESULT_HASH:
        raise ValueError("the pinned Rust Result source changed")
    spans = []
    require(result.read_text(), RESULT_SOURCE, "match self { Ok(t) => op(t), Err(e) => Err(e), }", spans)
    require(result.read_text(), RESULT_SOURCE, "pub const fn is_ok(&self) -> bool { matches!(*self, Ok(_)) }", spans)
    option = result.with_name("option.rs")
    require(option.read_text(), "core/src/option.rs",
            "match self { Some(v) => Ok(v), None => Err(err()), }", spans)
    entry = (source / ENTRY).read_text()
    marker = "pub fn invoke_host_function<T, I, LI>("
    marker_tail = "    if have_trace_hook {\n"
    function, end, _ = entry.partition(marker)[2].partition("\n}\n")
    if entry.count(marker) != 1 or not end or function.count(marker_tail) != 1:
        raise ValueError("cannot isolate the enforcing invocation's publication tail")
    require(function, ENTRY, "host.invoke_function(host_function)", spans)
    event_body = entry.partition("pub fn encode_contract_events(")[2].partition("\n}\n")[0]
    require(event_body, ENTRY, "!e.failed_call && e.event.type_ != ContractEventType::Diagnostic", spans)
    tail = marker_tail + function.partition(marker_tail)[2]
    projected = replace_once(tail, "host.set_trace_hook(None)?;", "clear_trace?;")
    projected = replace_once(projected, "let (storage, events) = host.try_finish()?;", "finish?;")
    projected = replace_once(projected, """    if enable_diagnostics {
        extract_diagnostic_events(&events, diagnostic_events);
    }
""", "")
    projected = replace_once(projected, """result.and_then(|res| {
        let mut encoded_result_sc_val = vec![];
        metered_write_xdr(&budget, &res, &mut encoded_result_sc_val).map(|_| encoded_result_sc_val)
    })""", "match invoked { Ok(_) => encode_return, Err(error) => Err(error) }")
    projected = replace_once(projected, "encoded_invoke_result.is_ok()", "matches!(encoded_invoke_result, Ok(_))")
    projected, calls = re.subn(r"let ledger_changes = get_ledger_changes\(\n.*?\n        \)\?;",
                               "let ledger_changes = ledger?;", projected, flags=re.DOTALL)
    if calls != 1:
        raise ValueError("cannot project the pinned ledger-change call")
    projected = replace_once(projected, "encode_contract_events(budget, &events)?", "encode_events?")
    projected = replace_once(projected, """Ok(InvokeHostFunctionResult {
            encoded_invoke_result,
            ledger_changes,
            encoded_contract_events,
        })""", "Ok((encoded_invoke_result, Some(ledger_changes), Some(encoded_contract_events)))")
    projected = replace_once(projected, """Ok(InvokeHostFunctionResult {
            encoded_invoke_result,
            ledger_changes: vec![],
            encoded_contract_events: vec![],
        })""", "Ok((encoded_invoke_result, None, None))")
    rust = (
        "pub fn publish(have_trace_hook: bool, clear_trace: Result<(), u64>, finish: Result<(), u64>,\n"
        "    invoked: Result<u64, u64>, encode_return: Result<u64, u64>, ledger: Result<u64, u64>,\n"
        "    encode_events: Result<u64, u64>)\n"
        "    -> Result<(Result<u64, u64>, Option<u64>, Option<u64>), u64> {\n"
        f"{projected}\n}}\n"
    )
    ledger_rust, ledger_source = project_ledger_row(entry, spans)
    return rust + ledger_rust, {"original_publication_tail": tail, "original_ledger_row": ledger_source,
                  "library_excerpts": spans,
                  "rust_result_source_sha256": RESULT_HASH}


def check_lean(args, output, rust):
    project = output / "projection"
    (project / "src").mkdir(parents=True)
    (project / "Cargo.toml").write_text('[package]\nname = "native_invoke_publication"\nversion = "0.0.0"\nedition = "2021"\n')
    lib = project / "src/lib.rs"
    lib.write_text(rust)
    llbc = output / "publication.llbc"
    proof = output / "proof"
    proof.mkdir()
    with (output / "translation.log").open("w") as log:
        subprocess.run([args.charon, "cargo", "--preset=aeneas", "--sysroot", "default", "--dest-file", llbc,
                        "--start-from", "crate::publish", "--start-from", "crate::ledger_row", "--", "--lib"], cwd=project, stdout=log,
                       stderr=subprocess.STDOUT, check=True)
        if json.loads(llbc.read_bytes())["has_errors"]:
            raise ValueError("Charon reported errors in the publication projection")
        subprocess.run([args.aeneas, "-backend", "lean", "-dest", proof, "-namespace", f"{NAME}.Code",
                        "-subdir", f"{NAME}/Code", "-use-lean-modules", "false", "-split-files",
                        "-abort-on-error", llbc], stdout=log, stderr=subprocess.STDOUT, check=True)
    types = proof / NAME / "Code/Types.lean"
    qualification = scope_generated_discriminants(types, f"{NAME}.Code")
    bridge = proof / f"{NAME}/Bridge.lean"
    shutil.copyfile(EXAMPLE / "Bridge.lean", bridge)
    audits = [line.removeprefix("#audit_soroban_theorem ") for line in bridge.read_text().splitlines()
              if line.startswith("#audit_soroban_theorem ")]
    if audits != THEOREMS:
        raise ValueError("the publication theorem audits changed")
    env = {**os.environ, "LEAN_PATH": str(proof)}
    files = [proof / NAME / name for name in ("Code/Types.lean", "Code/Funs.lean", "Bridge.lean")]
    with (output / "lean.log").open("w") as log:
        for file in files:
            subprocess.run(["lake", "env", "lean", f"--root={proof}", "-o", file.with_suffix(".olean"), file],
                           cwd=args.lean_env, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    return {"projection_sha256": digest(lib), "llbc_sha256": digest(llbc), "checked_theorems": audits,
            "discriminant_qualification": qualification,
            "lean_sources_sha256": {file.relative_to(proof).as_posix(): digest(file) for file in files}}


def check_native(args, source, output, lock, revision):
    entry = source / ENTRY
    with entry.open("ab") as file:
        file.write(b"\n\n" + (EXAMPLE / "probe.rs").read_bytes())
    wasm = output / "contract.wasm"
    subprocess.run([args.wat2wasm, "--enable-annotations", EXAMPLE / "contract.wat", "-o", wasm], check=True)
    runtime = output / "runtime"
    (runtime / "src").mkdir(parents=True)
    (runtime / "Cargo.toml").write_text(
        '[package]\nname = "native_publication_probe"\nversion = "0.0.0"\nedition = "2021"\n\n'
        '[dependencies]\nsoroban-env-host = { path = "../source/soroban-env-host" }\n'
    )
    (runtime / "src/main.rs").write_text(
        'fn main() -> Result<(), Box<dyn std::error::Error>> {\n'
        '    let path = std::env::args_os().nth(1).expect("contract fixture");\n'
        '    soroban_env_host::e2e_invoke::native_invoke_publication_probe(&std::fs::read(path)?)?;\n'
        '    Ok(())\n}\n'
    )
    (runtime / "Cargo.lock").write_bytes(lock)
    env = {**os.environ, "RUSTUP_TOOLCHAIN": RUST_TOOLCHAIN, "GIT_REVISION": revision}
    with (output / "runtime.log").open("w") as log:
        subprocess.run(["cargo", "build"], cwd=runtime, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
        resolved = {item for item in packages((runtime / "Cargo.lock").read_text()) if item[0] != "native_publication_probe"}
        if not resolved <= packages(lock.decode()):
            raise ValueError("the native probe resolved dependencies outside the pinned lock")
        result = subprocess.run(["cargo", "run", "--locked", "--", wasm], cwd=runtime, env=env,
                                stdout=subprocess.PIPE, stderr=log, text=True, check=True)
    observations = output / "native-observations.txt"
    observations.write_text(result.stdout)
    if result.stdout.splitlines() != NATIVE:
        raise ValueError("the encoded InvokeContract publication probe observed an unexpected outcome")
    return {"observations": NATIVE, "observations_sha256": digest(observations),
            "artifact_sha256": digest(wasm), "wat_sha256": digest(EXAMPLE / "contract.wat"),
            "probe_sha256": digest(EXAMPLE / "probe.rs"), "runtime_lock_sha256": digest(runtime / "Cargo.lock")}


def check(args):
    for option in ("output", "charon", "aeneas", "lean_env"):
        setattr(args, option, getattr(args, option).resolve())
    output = args.output
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    if subprocess.check_output([args.charon, "version"], text=True).strip() != CHARON_VERSION:
        raise ValueError(f"use Charon {CHARON_VERSION}")
    if subprocess.check_output([args.charon, "toolchain-version"], text=True).strip() != RUST_TOOLCHAIN:
        raise ValueError(f"use Rust {RUST_TOOLCHAIN}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_bytes())
    revision = inventory["host_revision"]
    lock = verify_lock(args.host, inventory)
    source = output / "source"
    archive(args, revision, source)
    rust, projection = project(args, source)
    native = check_native(args, source, output, lock, revision)
    lean = check_lean(args, output, rust)
    report = output / "native-invoke-publication.json"
    report.write_text(json.dumps({
        "scope": "pinned-enforcing-InvokeContract-publication-after-host-return",
        "host_revision": revision, "protocol": inventory["protocol"], "host_sources_sha256": SOURCES,
        "host_lock_sha256": digest(source / "Cargo.lock"), "rust_toolchain": RUST_TOOLCHAIN,
        "charon_sha256": digest(args.charon), "aeneas_sha256": digest(args.aeneas),
        "projection": projection, "native_probe": native, "lean_audit": lean,
        "boundaries": [
            "The extracted tail starts with the returned Host result and treats trace cleanup, try_finish, XDR encoding, ledger-delta construction and event encoding as projected stage results.",
            "The theorem describes outputs returned to the embedder. Internal rollback, ledger commit, per-entry delta construction, budget effects and XDR codec correctness require separate correspondence.",
            "Diagnostic extraction is an out-of-band sink executed after successful try_finish. The native failing fixture observes a diagnostic failed-call event while returning empty publication vectors.",
        ],
    }, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for argument in ("host", "output", "charon", "aeneas", "lean-env"):
        parser.add_argument(f"--{argument}", type=Path, required=True)
    parser.add_argument("--wat2wasm", default="wat2wasm")
    try:
        check(parser.parse_args())
    except (KeyError, OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native InvokeContract publication audit failed: {error}\n")
