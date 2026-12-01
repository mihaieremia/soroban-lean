"""Audit the Protocol 28 enforcing-mode storage constructors and mutation paths."""

from hashlib import sha256
import json
import os
import re
import subprocess

BODIES = {
    "e2e_invoke::build_storage_footprint_from_xdr": "b2ef592225807930a5959286cfb257638a2cee5c690b207c16fba854c6dac81e",
    "e2e_invoke::build_storage_map_from_xdr_ledger_entries": "939ce9e365efee29e009518acc2a165a7d4c685f548cbc86fe71b78e84f301ca",
    "e2e_invoke::storage_internal_error": "e4edd57a97c4c20007c73bcecd84b6482fd22274243d4313d17e20b1f2e37606",
    "ledger_info::get_key_durability": "1024c018599bc2e106ed6571bba9be41d2a1c834a3a64c676bcba2bd1143a88b",
    "host::metered_map::{MeteredOrdMap<K, V, Ctx>}::insert": "d93f6d9d4b414302b823955a7daf5d1898cc88174ec1c4485c27b9986324bfd5",
    "host::metered_map::{MeteredOrdMap<K, V, Ctx>}::from_exact_iter": "0832e029f075f0ef749274bbaf0a59bce4b781333c53b7d9e2b6683b58e6d69e",
    "host::metered_map::{MeteredOrdMap<K, V, Ctx>}::from_map": "09bf07a4f62767efb1e3c903ab4162a6d635e62556f48b4d7ee2a2486459dae0",
    "host::metered_map::{MeteredOrdMap<K, V, Ctx>}::charge_scan": "1b4de3aaaaf311c1f0d52d14eea9cae80ba2f43c3a527fbbda1d0c6252f98623",
    "host::metered_clone::MeteredClone::charge_deep_clone": "bb4f1c1e52564631e634d5abb2e374c0f8226ed8e58ab278ba48d2012a84d6d5",
    "host::metered_clone::{impl MeteredClone for Vec<C>}::charge_for_substructure":
        "033a728e10d266ae93b2d4b1d9d9df843a7563eb194bcc2cad204054356e9442",
    "host::metered_clone::{impl MeteredAlloc<T> for Rc<T>}::metered_new":
        "acc40b2c571c8a03c1b329790f9851ee74b5d34ff8ab31356bdc23ff43e9e7d3",
    "host::ledger_entry::{LazyLedgerEntry}::from_encoded": "807001cbe83ca005d51e18adf97fcf25ceadd050dd1a4c6b9ab90fabf1ac681a",
    "storage::{Storage}::put_opt_helper": "765dc0c065290e7277419107f4be6c3b3d4769fe9917ab74589aaa1af1b9bc87",
    "storage::{Storage}::apply_ttl_extension": "1337c2a003e72e1570ce9299667839b4ae5f606c645fac8a11ff2c6e1c4716d6",
    "storage::{Storage}::check_supported_ledger_entry_type": "4d2b570ecc17006c456790e0c0c3644ef260af0f0888518a3fd6a9b9c315e242",
    "host::ledger_entry::{LazyLedgerEntry}::from_decoded": "0e3bc41d1ee683d41e61bd6e01e1653fd04a54c3a9e2ecaaec7fb758115b4684",
}
TTL_BODIES = {
    "storage::{Storage}::extend_ttl": "d9d3ad6bd783d37b738389cfa332df5c83e49c84a4ac7430d87b92c71069b0b6",
    "storage::{Storage}::prepare_extend_ttl": "63b397a180935e846a24a2d8b9c1d78730f8b047127ca8dd357db53277783b92",
    "ledger_info::{LedgerInfo}::max_live_until_ledger_checked":
        "3f19f17e4c2b2f6272646ec093dde5cf9dc8af63f9546d51260c0ed5cfa14285",
}
LAZY_ENTRY_BODIES = {
    "host::ledger_entry::{LazyLedgerEntry}::decoded":
        "24a764ae5efbd9f95fe4b817fe930b8c54a3db7eb726eb8617089c39e219434e",
    "host::metered_xdr::metered_from_xdr_with_budget":
        "6d8b168b38ed47c3e590e760d5a9018d59615ed983d4d9cbf2d72e0e149b202e",
    "storage::{Storage}::try_get_full_helper":
        "1b864c94b9709436200961ed3a25aabb581e541b963863ba830a9a1c390fe43c",
    "host::metered_clone::charge_heap_alloc":
        "086ca4c396ca759b85f5f8a4f14cc9617da4babc4f98c177770b09191a6055b8",
    "host::metered_clone::{impl MeteredAlloc<T> for Rc<T>}::metered_new":
        "acc40b2c571c8a03c1b329790f9851ee74b5d34ff8ab31356bdc23ff43e9e7d3",
}


def audit_bodies(llbc, pretty, fingerprints):
    encoded = llbc.read_bytes()
    if json.loads(encoded)["has_errors"]:
        raise ValueError("Charon reported errors in the native storage admission LLBC")
    for name, fingerprint in fingerprints.items():
        marker = f"// Full name: soroban_env_host::{name}\n"
        body, close, _ = pretty.partition(marker)[2].partition("\n}\n")
        if not close or pretty.count(marker) != 1 or sha256((marker + body + close).encode()).hexdigest() != fingerprint:
            raise ValueError(f"reviewed native storage body drifted: {name}")
    return {"body_sha256": fingerprints, "llbc_sha256": sha256(encoded).hexdigest()}


def audit_admission(llbc, pretty, lean):
    evidence = audit_bodies(llbc, pretty, BODIES)
    sizes = {}
    for symbol, native in (("vectorHeaderSize", "Vec_Global"), ("lazyEntrySize", "LazyLedgerEntry")):
        size, = re.findall(rf"fn impl_DeclaredSizeForMetering_for_{native}::DECLARED_SIZE\b"
                           r"[^\n]*\n[^\{]*\{[^}]*= const (\d+)u64", pretty)
        sizes[symbol] = int(size)
    lean.write_text("import Init\n\nnamespace NativeStorageHas.AdmissionMir\n\n"
                    + "".join(f"def {name} : UInt64 := {size}\n" for name, size in sizes.items())
                    + "\nend NativeStorageHas.AdmissionMir\n")
    return {**evidence,
            "declared_sizes": sizes, "generated_lean_sha256": sha256(lean.read_bytes()).hexdigest()}


def extract(source, output, charon, revision, name, flags):
    llbc = output / f"{name}.llbc"
    command = [charon, "cargo", "--preset=aeneas", "--precise-drops", "--inline-anon-consts",
               "--sysroot", "default", "--dest-file", llbc, *flags,
               "--", "-p", "soroban-env-host", "--lib", "--locked", "--release"]
    with (output / f"{name}-charon.log").open("w") as log:
        subprocess.run(command, cwd=source, check=True, env={**os.environ, "GIT_REVISION": revision},
                       stdout=log, stderr=subprocess.STDOUT)
    pretty = subprocess.check_output(
        [charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc], text=True,
    )
    (output / f"{name}.llbc.txt").write_text(pretty)
    return llbc, pretty


def extract_admission(source, output, charon, revision, lean):
    flags = ["--start-from", "crate::e2e_invoke::build_storage_footprint_from_xdr",
               "--start-from", "crate::e2e_invoke::build_storage_map_from_xdr_ledger_entries",
               "--start-from", "crate::storage::_::put_opt_helper",
               "--start-from", "crate::storage::_::apply_ttl_extension",
               "--include", "crate::host::metered_map::_::insert",
               "--include", "crate::ledger_info::get_key_durability",
               "--opaque", "crate::budget", "--opaque", "crate::host::Host",
               "--opaque", "crate::host::error::DebugInfo"]
    llbc, pretty = extract(source, output, charon, revision, "admission", flags)
    return audit_admission(llbc, pretty, lean)


def extract_ttl(source, output, charon, revision):
    flags = ["--start-from", "crate::storage::_::extend_ttl",
             "--start-from", "crate::storage::_::prepare_extend_ttl",
             "--start-from", "crate::ledger_info::_::max_live_until_ledger_checked",
             "--include", "crate::ledger_info::get_key_durability",
             "--opaque", "crate::host", "--opaque", "crate::budget",
             "--opaque", "crate::storage::_::try_get_host_ledger_entry"]
    llbc, pretty = extract(source, output, charon, revision, "storage-ttl", flags)
    return audit_bodies(llbc, pretty, TTL_BODIES)


def audit_lazy_entry(llbc, pretty, lean):
    evidence = audit_bodies(llbc, pretty, LAZY_ENTRY_BODIES)
    size, = re.findall(r"fn impl_DeclaredSizeForMetering_for_LedgerEntry::DECLARED_SIZE\b"
                       r"[^\n]*\n[^\{]*\{[^}]*= const (\d+)u64", pretty)
    enum_name = [{"Ident": [part, 0]} for part in
                 ("stellar_xdr", "generated", "contract_cost_type", "ContractCostType")]
    enum, = (item for item in json.loads(llbc.read_bytes())["translated"]["type_decls"]
             if item and item["item_meta"]["name"] == enum_name)
    variant, = (item for item in enum["kind"]["Enum"] if item["name"] == "ValDeser")
    tag_type, discriminant = variant["discriminant"]["Signed"]
    if tag_type != "I32" or int(discriminant) != 7:
        raise ValueError("unexpected ledger entry deserialization charge kind")
    lean.write_text("import SorobanLean.Host.BudgetDispatch\n\n"
                    "namespace NativeStorageHas.LazyEntryMir\nopen SorobanLean.Host.Budget\n\n"
                    f"def deserKind : CostType := {discriminant}\ndef entrySize : UInt64 := {size}\n\n"
                    "end NativeStorageHas.LazyEntryMir\n")
    return {**evidence, "ledger_entry_size": int(size), "deser_cost_discriminant": int(discriminant),
            "generated_lean_sha256": sha256(lean.read_bytes()).hexdigest()}


def extract_lazy_entry(source, output, charon, revision, lean):
    flags = ["--start-from", "crate::host::ledger_entry::_::decoded",
             "--start-from", "crate::host::metered_xdr::metered_from_xdr_with_budget",
             "--start-from", "crate::storage::_::try_get_full_helper",
             "--opaque", "crate::budget", "--opaque", "crate::host::Host",
             "--opaque", "crate::host::error::DebugInfo",
             "--opaque", "crate::storage::_::try_get_host_ledger_entry"]
    llbc, pretty = extract(source, output, charon, revision, "storage-lazy-entry", flags)
    return audit_lazy_entry(llbc, pretty, lean)
