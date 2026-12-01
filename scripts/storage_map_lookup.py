"""Audit the fixed portions of Protocol 28's two durable map lookups."""

from hashlib import sha256
import json
import os
import re
import subprocess

MAP = "soroban-env-host/src/host/metered_map.rs"
PREFIX = "soroban_env_host::host::metered_map::"
IMPL = PREFIX + "{MeteredOrdMap<K, V, Ctx>}::"
ROOTS = ("native_footprint_get", "native_storage_get", "native_footprint_entry_size", "native_storage_entry_size")
BODIES = {
    "\nfn " + IMPL + "find<": "5614e788e9b98524ab9a7a90677f1f7de48a4f663a56ee3e9a0af3f1afc0f46d",
    "\npub fn " + IMPL + "get<": "77c725304a7ee5764cdcfa3658eb9cda19c7882bbf2ef07e31a928eafe4dbd70",
    f"// Full name: {IMPL}charge_access\n": "623ea2784d5f60ba96e9b11afc577d6a175fddbb65b2a85a672bf652f4dcbba1",
    f"// Full name: {IMPL}charge_binsearch\n": "f0506604a8531efa15f6d1e56ed26cfd0673a6ad9253c050cd97d33b990729bd",
    f"// Full name: {PREFIX}native_footprint_get\n": "49b15def365e32504fb3075ec4a3269fc53c37de1c775358501044f632a64b28",
    f"// Full name: {PREFIX}native_storage_get\n": "2c9b157c167f84ee6b6e752d634531b68b64c824e105044ed5e7a63d5e5d37f3",
    f"// Full name: {PREFIX}native_footprint_entry_size\n": "c686b93edb4bb1c25413b8c27413d119680cf059e40e188ccd971290ace9e830",
    f"// Full name: {PREFIX}native_storage_entry_size\n": "087d7aa52ae0b1b561829bc1c153e3de1f0e08aee9feea759511c4f94152f4ac",
    "// Full name: soroban_env_host::host::metered_vector::binary_search_by_pre_rust_182\n":
        "5d231c6cb7f5160efc9e962e8483a59f14eb93343e3fbad964e2c9b09243d1cf",
    f"// Full name: {IMPL}find::{{impl FnMut<(&'_3 (K, V),), Ordering> for "
    f"{PREFIX}{{MeteredOrdMap<K, V, Ctx>[TraitClause4, TraitClause5, TraitClause6]}}::find::"
    "{closure}<'_0, '_1, '_2, K, V, Ctx, Q>}::call_mut\n":
        "125b1af9886b551e87fab5e0c03ab03a2ff4c397de470ac368fec680ed1a2b70",
}


def audit_map_lookup(llbc, pretty, lean):
    data = json.loads(llbc.read_bytes())
    if data["has_errors"]:
        raise ValueError("Charon reported errors in the native storage map LLBC")
    bodies = {}
    for marker, expected in BODIES.items():
        body, close, _ = pretty.partition(marker)[2].partition("\n}\n")
        if not close or pretty.count(marker) != 1 or sha256((marker + body + close).encode()).hexdigest() != expected:
            raise ValueError(f"reviewed native storage map body drifted: {marker.strip()}")
        bodies[marker] = body
    sizes = [re.findall(r"-> \[u8; (\d+)usize\]", bodies[f"// Full name: {PREFIX}{root}\n"])
             for root in ROOTS[2:]]
    [footprint], [storage] = sizes
    search = bodies[f"// Full name: {IMPL}charge_binsearch\n"]
    width, = re.findall(r"saturating_sub\(const (\d+)u32,", search)
    extra, = re.findall(r"saturating_add\([^,]+, const (\d+)u32\)", search)
    kind, = re.findall(r"= ContractCostType::(\w+) \{", search)
    access = bodies[f"// Full name: {IMPL}charge_access\n"]
    count, = re.findall(r"charge_access[^\n]*const (\d+)usize,", bodies["\npub fn " + IMPL + "get<"])
    if "leading_zeros" not in search or f"= ContractCostType::{kind} {{" not in access or kind != "MemCpy":
        raise ValueError("unexpected storage map cost formula")
    enum_name = [{"Ident": [part, 0]} for part in
                 ("stellar_xdr", "generated", "contract_cost_type", "ContractCostType")]
    enum, = (item for item in data["translated"]["type_decls"] if item and item["item_meta"]["name"] == enum_name)
    variant, = (item for item in enum["kind"]["Enum"] if item["name"] == kind)
    tag_type, tag = variant["discriminant"]["Signed"]
    if tag_type != "I32" or int(tag) != 2:
        raise ValueError("unexpected map copy cost discriminant")
    lean.write_text(
        "import SorobanLean.Host.BudgetDispatch\n\n"
        "namespace NativeStorageHas.MapLookupMir\nopen SorobanLean.Host.Budget\n\n"
        f"def kind : CostType := {tag}\ndef footprintSize : UInt64 := {footprint}\n"
        f"def storageSize : UInt64 := {storage}\ndef accessCount : UInt64 := {count}\n"
        f"def searchInput (entrySize length : UInt64) : Option UInt64 :=\n"
        f"  some (satMul entrySize (UInt64.ofNat ({width} - length.toBitVec.clz.toNat + {extra})))\n\n"
        "end NativeStorageHas.MapLookupMir\n"
    )
    return {"body_sha256": BODIES, "llbc_sha256": sha256(llbc.read_bytes()).hexdigest(),
            "generated_lean_sha256": sha256(lean.read_bytes()).hexdigest(), "kind": kind,
            "footprint_size": int(footprint), "storage_size": int(storage), "access_count": int(count)}


def extract_map_lookup(source, output, charon, revision, harness, lean):
    with (source / MAP).open("ab") as native:
        native.write(harness.read_bytes())
    llbc = output / "map-lookup.llbc"
    command = [charon, "cargo", "--preset=aeneas", "--precise-drops", "--inline-anon-consts",
               "--sysroot", "default", "--dest-file", llbc]
    for root in ROOTS:
        command.extend(("--start-from", f"crate::host::metered_map::{root}"))
    for method in ("get", "find", "charge_binsearch", "charge_access"):
        command.extend(("--include", f"crate::host::metered_map::_::{method}"))
    command.extend(("--include", "crate::host::declared_size",
                    "--include", "crate::host::metered_vector::binary_search_by_pre_rust_182"))
    for name in ("crate::budget",
                 "crate::host::Host", "crate::host::error::DebugInfo"):
        command.extend(("--opaque", name))
    command.extend(("--", "-p", "soroban-env-host", "--lib", "--locked", "--release"))
    with (output / "map-lookup-charon.log").open("w") as log:
        subprocess.run(command, cwd=source, check=True, env={**os.environ, "GIT_REVISION": revision},
                       stdout=log, stderr=subprocess.STDOUT)
    pretty = subprocess.check_output(
        [charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc], text=True,
    )
    (output / "map-lookup.llbc.txt").write_text(pretty)
    return audit_map_lookup(llbc, pretty, lean)
