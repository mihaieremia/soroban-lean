#!/usr/bin/env python3
"""Audit the pinned Stellar Asset Contract classic credit-asset trustline debit and existing-contract credit."""

import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from extract import executable
from test_native_budget import digest
from test_native_refcell_effects import CHARON_VERSION, RUST_TOOLCHAIN


ROOT = Path(__file__).resolve().parents[1]
ASSET = "soroban-env-host/src/builtin_contracts/stellar_asset_contract"
CONTRACT = f"{ASSET}/contract.rs"
HOST_SOURCES = {
    CONTRACT: "5fe6f53f7da37861501ae6e6205907f3473679a8cabe1eca61759d50210e997a",
    f"{ASSET}/storage_types.rs": "655a0cec594b78db2eeccabfe03e27f2ae0537c65729e456b604cbbdb579f298",
    f"{ASSET}/balance.rs": "671ea7ffb78b3c59b97ce417fac9cb5b4a6c8af5a592d8d51bd0b8a344108d29",
    "soroban-env-host/src/builtin_contracts/contract_error.rs": "f763a1979d169c8df77ece0426b40a29686435b9b5da466243de60fd005761db",
    "soroban-env-host/src/host/data_helper.rs": "24f431604013d735654eec72c0fec8e41ff4dd9b3e353dbc0a641450062fa64b",
    "soroban-env-host/src/storage.rs": "03831101eefc0fa9957ec690152f932aec42b3f9b7282e4a60da813dd756e3aa",
}
STD_SOURCES = {
    "core/src/num/int_macros.rs": "c6809ba25662238982cbd7572b43ac44d3137e106213bf1e2db7b1371ce53cb6",
}
WRAPPER = b"""
#[allow(dead_code)]
pub(crate) fn native_sac_transfer_probe(
    host: &Host, from: Address, to: MuxedAddress, amount: i128,
) -> Result<(), HostError> {
    StellarAssetContract::transfer(host, from, to, amount)
}
"""
MODULE = "soroban_env_host::builtin_contracts::stellar_asset_contract"
BALANCE = MODULE + "::balance"
DATA = "soroban_env_host::host::data_helper::{Host}"
STORAGE = "soroban_env_host::storage::{Storage}"


def closure(function, trait, method, regions):
    parent = f"{BALANCE}::{function}"
    return f"{parent}::{{impl {trait} for {parent}::{{closure}}<{regions}>}}::{method}"


ACCOUNT_ASSET_ARGS = "Fn<(TrustLineAsset, AccountId, AccountId)>"
REVIEWED_DECLARATIONS = {
    MODULE + "::contract::native_sac_transfer_probe": "e1ca6c7add5b048a40a3566615ad8179414dc5b212f17593ef6156df2b415d78",
    MODULE + "::contract::{StellarAssetContract}::transfer":
        "303fba4a7dcc6f44548459a0cf71e6826f938337f0f28c8a2d3d84e07c9bf1bc",
    MODULE + "::contract::check_nonnegative_amount": "258fb5f92c56e407c3bb46f9a929dcbaa8183d87087f5e5f22f57d3085e2b436",
    BALANCE + "::spend_balance": "19937ad58b510daf0a9005e2052ded561a3de2c28ed2dd61fc8580c6bdf17cf6",
    BALANCE + "::spend_balance_no_authorization_check": "9d1622e476cd4d2ddbb7dd5140e7463b033fbaa2cfdafd2ca89c1eca8eb7d118",
    BALANCE + "::is_authorized": "86b6c1daa1815164b054b1538301453dd1bfb75c7c05d4cfcf06a88dab5f2ba4",
    BALANCE + "::is_account_authorized": "2cfb4c1c6cf769e2a807eae2454632c425a26aee27d16920b9dddbace163a04b",
    BALANCE + "::is_trustline_authorized": "89f096cc936f4f68878e4ca30d9b45bc7dbd5730bf8729db6892d4e99216f2a7",
    BALANCE + "::get_trustline_flags": "ce09c130edb731eec0e8024063491b6dbbd7a63d3b39747604132cfbeeeaeb4a",
    BALANCE + "::transfer_classic_balance": "bb362a7ab17f6eadc7ddcc302f4a910ef9f9ef113e4c19ccfe5d288f371585a6",
    BALANCE + "::transfer_trustline_balance": "2ad39598ce6a73d52ca772969dcf96a77841bf341d98fcf077b32aef73f6479d",
    BALANCE + "::read_trustline_entry": "050179226eae733738c586ca6389cf54225ea1148f07e8e6a6cac8c5389ff56a",
    BALANCE + "::get_min_max_trustline_balance": "dee099d75c808bab70add778ad547004b05412316cccebf496c74e59dbf5dcf7",
    DATA + "::with_mut_storage": "79c0e70b9b5de7d1abb01986a859404dae0295363d5d726e6122d5ec9f0b3885",
    DATA + "::to_trustline_key": "8f4d5d84e1aeee8d1fc79f11f884b9a568cdd31f7ba3b203467ed67d6b5e7408",
    DATA + "::modify_ledger_entry_data": "69c970eee54c58747608aa4fc559f8cefbad7e31c6b6c22a6ab95f3b63684836",
    STORAGE + "::put": "dab595eb5d7d0419417b36065143271d5e956055a530a3e3b15bbac1cdcce302",
    STORAGE + "::put_opt": "7b5ffd1c26590efbf1fbd602c3c41aba0c24f1c10b5000b54b1a306091f5024f",
    STORAGE + "::put_opt_helper": "ca8f3e4631a3102dd2f98f75ed0bbfc4787984d2355077a54f2b45f9b1565954",
    "core::num::{i64}::checked_add": "cf8c91d74106c570bbbd85e93b3ebd46bb687f362b701e0f92dbff1286d0cae3",
    "core::num::{i128}::checked_add": "0fad8a4b331e54aa05df5d1379131df2502b2329b5e8f2b96ffa21d48e8a7e88",
    BALANCE + "::receive_balance": "58950cc573b7f51e131b2422180e685c6cbeaae711085faa82d33bc7c1f6aa5c",
    BALANCE + "::write_contract_balance": "f211f39d0bd8ce9d23999c07e84488b8e3db60e11071ecb06387617ea29e67f0",
    BALANCE + "::receive_balance::{impl FnOnce<()> for " +
        BALANCE + "::receive_balance::{closure#1}<'_0>}::call_once":
        "7596c9f95f496280d19e5cf09ac7b823c6708121e319d8bb580ca717b66859c4",
    closure("transfer_classic_balance", ACCOUNT_ASSET_ARGS, "call", "'_0, '_1"):
        "c3f908936438d683f9cf2cc18941cc26fa9d02fe2e0911dd44fd4f7ba2a4a455",
    closure("is_account_authorized", ACCOUNT_ASSET_ARGS, "call", "'_0"):
        "102ba64818e60ceaf929b035104c0e9f79126cf205e93b2cfff740a697b6736f",
    closure("transfer_trustline_balance", "FnOnce<(&'_4 mut Storage,)>", "call_once", "'_0, '_1, '_2, '_3"):
        "aa2f0ce51a4e879256e0e6c24917abdcd3e38567c20d3cbf849efbdc6d3ccdc2",
    closure("get_trustline_flags", "FnOnce<(&'_2 mut Storage,)>", "call_once", "'_0, '_1"):
        "2d7d4e8b132f9dc8ee07c9da330f3b7d0c71e067267e28e9ee62515297546534",
    closure("read_trustline_entry", "FnOnce<()>", "call_once", "'_0, '_1"):
        "b80b3c3d283a204ab13b9281580a1ef9f2ba34814aaf8e18852e9fd0a30949db",
}
THEOREMS = [f"NativeSacTrustline.{name}" for name in (
    "valid_liabilities_subtraction", "bounds_matches", "update_matches",
    "staged_write_fields", "credit_route_matches", "spend_credit_matches",
    "checked_add_i128_matches", "receive_existing_matches", "credit_existing_matches", "debit_credit_matches",
)]


def audit_declarations(text):
    for name, expected in REVIEWED_DECLARATIONS.items():
        candidates = (
            f"\n// Full name: {name}\n", f"\nfn {name}<", f"\npub fn {name}<", f"\npub fn {name}(",
        )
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
    for source, expected in HOST_SOURCES.items():
        if digest((directory / source).read_bytes()) != expected:
            raise ValueError(f"pinned host source changed: {source}")
    with (directory / CONTRACT).open("ab") as entry:
        entry.write(b"\n" + WRAPPER)


def check_lean(proof, reuse):
    project = reuse.resolve() if reuse else ROOT
    if reuse:
        sources = ("lean-toolchain", "lakefile.toml", "lake-manifest.json", "SorobanLean.lean")
        sources = [*sources, *(path.relative_to(ROOT) for path in (ROOT / "SorobanLean").rglob("*.lean"))]
        for source in sources:
            if digest((project / source).read_bytes()) != digest((ROOT / source).read_bytes()):
                raise ValueError(f"reused Lean project source differs: {source}")
    proof.mkdir()
    bridge = proof / "Trustline.lean"
    shutil.copyfile(ROOT / "examples/native-sac-trustline/Trustline.lean", bridge)
    audits = [line.split()[1] for line in bridge.read_text().splitlines()
              if line.startswith("#audit_soroban_theorem ")]
    if audits != THEOREMS:
        raise ValueError("native SAC trustline proof audits changed")
    subprocess.run(["lake", "build", "SorobanLean.ProofAudit"], cwd=project, check=True)
    subprocess.run([
        "lake", "env", "lean", f"--root={proof}", "-o", bridge.with_suffix(".olean"), bridge,
    ], cwd=project, check=True)
    return bridge, audits


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty evidence directory: {output}")
    inventory = json.loads((ROOT / "coverage/protocol-30.json").read_bytes())
    revision = inventory["host_revision"]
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
    llbc = output / "trustline.llbc"
    asset = "crate::builtin_contracts::stellar_asset_contract"
    wrapper = f"{asset}::contract::native_sac_transfer_probe"
    asset_methods = (
        "contract::_::transfer", "contract::check_nonnegative_amount", "balance::spend_balance",
        "balance::spend_balance_no_authorization_check", "balance::is_authorized", "balance::is_account_authorized",
        "balance::is_trustline_authorized", "balance::get_trustline_flags", "balance::transfer_classic_balance",
        "balance::transfer_trustline_balance", "balance::read_trustline_entry", "balance::get_min_max_trustline_balance",
        "balance::receive_balance", "balance::write_contract_balance",
    )
    includes = (
        wrapper, *(f"{asset}::{method}" for method in asset_methods),
        "crate::host::data_helper::_::with_mut_storage", "crate::host::data_helper::_::to_trustline_key",
        "crate::host::data_helper::_::modify_ledger_entry_data", "crate::storage::Storage",
        "crate::storage::_::put", "crate::storage::_::put_opt", "crate::storage::_::put_opt_helper",
        "core::num::_::checked_add",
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
    (output / "trustline.llbc.txt").write_bytes(pretty)
    audit_declarations(pretty.decode())
    bridge, audits = check_lean(output / "proof", args.reuse_lean_project)

    report = output / "native-sac-trustline.json"
    report.write_text(json.dumps({
        "scope": "reviewed-pinned-llbc-credit-trustline-debit-and-existing-contract-credit",
        "host_revision": revision,
        "protocol": inventory["protocol"],
        "rust_toolchain": RUST_TOOLCHAIN,
        "charon_version": CHARON_VERSION,
        "targets": sorted(target["key"] for target in extraction["translated"]["target_information"]),
        "host_sources_sha256": HOST_SOURCES,
        "std_sources_sha256": STD_SOURCES,
        "reviewed_declarations_sha256": REVIEWED_DECLARATIONS,
        "llbc_sha256": digest(llbc.read_bytes()),
        "pretty_llbc_sha256": digest(pretty),
        "proof_source_sha256": digest(bridge.read_bytes()),
        "checked_theorems": audits,
        "boundaries": [
            "Activated typed Classic credit asset and sender address, with the SAC amount nonnegative and representable as i64.",
            "V1 liability subtraction must fit i64 when reached. Nonnegative buying liabilities and in-range limit suffice.",
            "Uses signed i64 arithmetic, XDR trustline projections, and enforcing-storage lookup and insertion effects.",
            "Amounts, trustline flags and liabilities, staged key, extension, ledger sequence, and absence of classic TTL are observed.",
            "Recipient balance already exists and decodes successfully at the persistent Balance key. Both native reads resolve the same entry.",
            "Signed i128 checked addition either preserves both flags and updates the amount or returns the contract OverflowError. Authorization is checked first.",
            "Recipient key and value conversion, metering, and storage internals are projected. The balance put precedes the TTL extension on the same persistent key.",
            "The debit-credit theorem composes staged effects. Dispatch, authorization trees, event emission, and final publication are outside this projection.",
        ],
    }, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--host", type=Path, required=True, help="checkout containing the pinned host revision")
    parser.add_argument("--charon", type=Path, help="pinned Charon binary")
    parser.add_argument("--reuse-lean-project", type=Path, help="local Lean project with byte-identical sources")
    parser.add_argument("--output", type=Path, required=True, help="empty evidence directory")
    try:
        check(parser.parse_args())
    except (OSError, KeyError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native SAC trustline audit failed: {error}\n")
