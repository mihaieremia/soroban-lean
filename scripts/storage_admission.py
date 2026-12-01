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


def audit_admission(llbc, pretty, lean):
    encoded = llbc.read_bytes()
    if json.loads(encoded)["has_errors"]:
        raise ValueError("Charon reported errors in the native storage admission LLBC")
    for name, fingerprint in BODIES.items():
        marker = f"// Full name: soroban_env_host::{name}\n"
        body, close, _ = pretty.partition(marker)[2].partition("\n}\n")
        if not close or pretty.count(marker) != 1 or sha256((marker + body + close).encode()).hexdigest() != fingerprint:
            raise ValueError(f"reviewed native storage admission body drifted: {name}")
    sizes = {}
    for symbol, native in (("vectorHeaderSize", "Vec_Global"), ("lazyEntrySize", "LazyLedgerEntry")):
        size, = re.findall(rf"fn impl_DeclaredSizeForMetering_for_{native}::DECLARED_SIZE\b"
                           r"[^\n]*\n[^\{]*\{[^}]*= const (\d+)u64", pretty)
        sizes[symbol] = int(size)
    lean.write_text("import Init\n\nnamespace NativeStorageHas.AdmissionMir\n\n"
                    + "".join(f"def {name} : UInt64 := {size}\n" for name, size in sizes.items())
                    + "\nend NativeStorageHas.AdmissionMir\n")
    return {"body_sha256": BODIES, "llbc_sha256": sha256(encoded).hexdigest(),
            "declared_sizes": sizes, "generated_lean_sha256": sha256(lean.read_bytes()).hexdigest()}


def extract_admission(source, output, charon, revision, lean):
    llbc = output / "admission.llbc"
    command = [charon, "cargo", "--preset=aeneas", "--precise-drops", "--inline-anon-consts",
               "--sysroot", "default", "--dest-file", llbc,
               "--start-from", "crate::e2e_invoke::build_storage_footprint_from_xdr",
               "--start-from", "crate::e2e_invoke::build_storage_map_from_xdr_ledger_entries",
               "--start-from", "crate::storage::_::put_opt_helper",
               "--start-from", "crate::storage::_::apply_ttl_extension",
               "--include", "crate::host::metered_map::_::insert",
               "--include", "crate::ledger_info::get_key_durability",
               "--opaque", "crate::budget", "--opaque", "crate::host::Host",
               "--opaque", "crate::host::error::DebugInfo",
               "--", "-p", "soroban-env-host", "--lib", "--locked", "--release"]
    with (output / "admission-charon.log").open("w") as log:
        subprocess.run(command, cwd=source, check=True, env={**os.environ, "GIT_REVISION": revision},
                       stdout=log, stderr=subprocess.STDOUT)
    pretty = subprocess.check_output(
        [charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc], text=True,
    )
    (output / "admission.llbc.txt").write_text(pretty)
    return audit_admission(llbc, pretty, lean)
