"""Audit the Protocol 28 enforcing-mode storage constructors and mutation paths."""

from hashlib import sha256
import json
import os
from pathlib import Path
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
    "ledger_info::{LedgerInfo}::min_live_until_ledger_checked":
        "2b7d81b546e46bec149993b99aa8be2a7c3c5e41e1f9e669732402bb2a5f0498",
    "e2e_invoke::context_internal_error": "b8ce48d4bab0eca748a22539279800c6b0a3dbaa2b9af7aa60fecc625f7b1a22",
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
SNAPSHOT_CLONE_BODIES = {
    "host::metered_map::{impl MeteredClone for MeteredOrdMap<K, V, Ctx>}::charge_for_substructure":
        "f07851c7c9330bb7936e5de0d2d3b84b41319c9dd9abd69f8916427e63eed1c2",
}
RESOURCE_INPUT_BODIES = {
    "e2e_invoke::build_restored_key_set": "1cc4c8d7908fd8ccf2dfc8f585754c68ac1f2b06d1efb757966ceb6c85c685cb",
    "host::metered_xdr::metered_from_xdr_with_budget":
        "4ce3dd451c5479a3c74f8ac65c6b47a4f0f9c0ee3a68dc77e0df10f4a2ea56b2",
}
HOST_SETUP_BODIES = {
    "e2e_invoke::invoke_host_function": "e46375b63257db2722180f48cae86869cbfe442a3539d7ab706260cb8305540b",
    "e2e_invoke::{Host}::build_auth_entries_from_xdr": "95ef2c048286bbe12bbde91a18ebed0b2fb692a643d0fd28368b2e91da255173",
    "host::metered_xdr::{Host}::metered_from_xdr": "e8b092cacf60ac4e3e96c36593d9d9a25081551e8a6e85d77ad0d1ed5f7c7414",
    "host::metered_clone::MeteredContainer::charge_bulk_init_cpy":
        "79252663bf3caba9e928464cbf356d9828d6b253f159abb00222a9e471350e68",
    "host::metered_clone::MeteredIterator::metered_collect":
        "d10116809df5446c070275fe7542f6e1463e8ee73ce21c60d233ce4dd04a212b",
}
RESOURCE_XDR_SOURCES = {
    "soroban_resources.rs": "a12ac96b152d624410665add34f2e41cdba481d5a5df36ee3f5c1c9406e5bd1d",
    "ledger_footprint.rs": "578ad61e450b2b7d2f6ce27998f21fb16fbeb02a96382480f2574f8edccbc89a",
    "ledger_key.rs": "84e8f2b735833983b7d02450043116006f84e3f14d8737ed697a11187da4615f",
    "ledger_key_account.rs": "cebef5cdc58db292c102e694742c80bb173cac8cf89febc0426aa2ae03432dfc",
    "ledger_key_contract_data.rs": "224fcd9ade76821fd42426e375065f1b95c78d6d8abd8ed814dd658117671a2e",
    "ledger_key_trust_line.rs": "e5d1433dfee268c6232d9193999afdb0ffc79359d15b7bb7cca63adb9c42837c",
    "ledger_key_contract_code.rs": "aca5ebb34bf18c8a5c54023ee65490f2fc2781ccd5c8e0f9ebe2982a94f71706",
    "contract_data_durability.rs": "128f224cf626a31d0a3c0aaf7ede9903aabbdc9bde66ac26ad540b4f7532b741",
    "sc_address.rs": "46c931fc65b9fced4f031d56bf11f8d24a4dc198f16d368eaa0f57598a25e09f",
    "public_key.rs": "101be395d9c3938e812d09873c5d332547025d772180ab111e991237b1fe36f3",
    "trust_line_asset.rs": "afccb3fdd11db8ce9680522be55209433cb64470e3e229a9bf19498208c543cd",
}
CLONE_BODIES = {
    "host::metered_clone::{impl MeteredClone for LedgerKey}::charge_for_substructure":
        "23274080c95b6a4b46c8f2a4551defd02d47e2de6df06782fb50cb397c3a04f9",
    "host::ledger_entry::ledger_entry_to_ledger_key":
        "ae6590bf7943e626fb7919d08e5ff5eed5fdc72d1d4a366b9cddfd286a42f9e5",
    **{f"host::metered_clone::{name}": fingerprint for name, fingerprint in {
        "MeteredClone::metered_clone": "cfde66e7417bd8884010a8887a7974c569b012abe49c570e6d8147416177da30",
        "charge_shallow_copy": "99e7787545f42240420ddf4202187d7456ae6fdac64ae0619df0d772c1854aa7",
        "charge_heap_alloc": "086ca4c396ca759b85f5f8a4f14cc9617da4babc4f98c177770b09191a6055b8",
    }.items()},
    **{f"host::metered_clone::{{impl MeteredClone for {typ}}}::charge_for_substructure": fingerprint
       for typ, fingerprint in {
        "ScVal": "6fc66f68bcd464df9179fa492bee329afc25529cba6b94c324986016cbb99c89",
        "ScMapEntry": "da1c03b697bc5cab5be28d6d9489db741456390e2ef1c88f75126bde9440bd92",
        "ScVec": "ea535ca7e5a0f2bb47abbfb7419c8ef33cd711f86d3c290a45d050b00940bb04",
        "ScMap": "3d39e64f0e0a082f75c26177fd5e866d4b644a6a0dbfa8bc3938c2f9e6afce5f",
        "Vec<C>": "033a728e10d266ae93b2d4b1d9d9df843a7563eb194bcc2cad204054356e9442",
        "BytesM<C>": "69e6deee11afc0ebfe894e33bc71f9e5636cca849493b2de7673172c6216f373",
        "StringM<C>": "5d6aa43fbce0837b00046f1ad90cda4a44f05a18609316cd7c0c7a73904ffd52",
        "LedgerEntry": "d17eedb98a8e673debea52deb5e3712e99673ec9f6ff5ca7a4ebfe66c942139c",
    }.items()},
    ("host::metered_clone::{impl MeteredClone for ScVal}::charge_for_substructure::"
     "{impl FnOnce<(&'_1 mut Budget,), Result<(), HostError>> for "
     "impl_MeteredClone_for_ScVal::charge_for_substructure::{closure}<'_0, T0>}::call_once"):
        "39f1f61f0b46c5857d3b41a869d60d331f104ffe6ede24356a1eef22e63ad70b",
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
    for symbol, native in (("vectorHeaderSize", "Vec_Global"), ("lazyEntrySize", "LazyLedgerEntry"),
                           ("ledgerKeySize", "LedgerKey")):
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
             "--start-from", "crate::ledger_info::_::min_live_until_ledger_checked",
             "--start-from", "crate::e2e_invoke::context_internal_error",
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


def extract_storage_clone(source, output, charon, revision):
    # Unrelated curve-scalar impls in this module use ark_ff GATs.
    flags = ["--start-from", "crate::host::ledger_entry::ledger_entry_to_ledger_key",
             "--start-from", "crate::host::metered_clone",
             "--exclude", "ark_ff",
             "--opaque", "crate::budget", "--opaque", "crate::host::Host",
             "--opaque", "crate::host::error::DebugInfo"]
    llbc, pretty = extract(source, output, charon, revision, "storage-clone", flags)
    return audit_bodies(llbc, pretty, CLONE_BODIES)


def extract_snapshot_clone(source, output, charon, revision):
    flags = ["--start-from", "crate::host::metered_map",
             "--opaque", "crate::budget", "--opaque", "crate::host::Host",
             "--opaque", "crate::host::error::DebugInfo"]
    llbc, pretty = extract(source, output, charon, revision, "storage-snapshot", flags)
    return audit_bodies(llbc, pretty, SNAPSHOT_CLONE_BODIES)


def extract_resource_inputs(source, output, charon, revision):
    flags = ["--start-from", "crate::e2e_invoke::build_restored_key_set",
             "--start-from", "crate::host::metered_xdr::metered_from_xdr_with_budget",
             "--opaque", "crate::budget", "--opaque", "crate::host::Host",
             "--opaque", "crate::host::error::DebugInfo"]
    llbc, pretty = extract(source, output, charon, revision, "restored-input", flags)
    evidence = audit_bodies(llbc, pretty, RESOURCE_INPUT_BODIES)
    cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")).resolve()
    for name, fingerprint in RESOURCE_XDR_SOURCES.items():
        sources = list(cargo_home.glob(f"registry/src/*/stellar-xdr-28.0.0/src/generated/{name}"))
        if not sources or any(sha256(path.read_bytes()).hexdigest() != fingerprint for path in sources):
            raise ValueError(f"unexpected Protocol 28 resource XDR source: {name}")
    return {**evidence, "xdr_sources_sha256": RESOURCE_XDR_SOURCES}


def extract_host_setup(source, output, charon, revision):
    flags = ["--start-from", "crate::e2e_invoke::invoke_host_function",
             "--opaque", "crate::host", "--opaque", "crate::budget", "--opaque", "crate::storage",
             "--include", "crate::storage::AccessType", "--exclude", "ark_ff"]
    llbc, pretty = extract(source, output, charon, revision, "host-entry", flags)
    return audit_bodies(llbc, pretty, HOST_SETUP_BODIES)
