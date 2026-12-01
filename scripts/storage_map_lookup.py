"""Audit the fixed portions of Protocol 28's two durable map lookups."""

from hashlib import sha256
import json
import os
from pathlib import Path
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
    "// Full name: soroban_env_common::compare::{impl Compare<Rc<T>, Clause0_Error> for C}::compare\n":
        "7e01dd872103b56204a87fe6fe6aec44dbcb5186ffd4e247092f5cd1cdb48e34",
    "// Full name: soroban_env_common::compare::{impl Compare<(T, U, V), E> for C}::compare\n":
        "9fbc53f9a4084bccfde2da198327b2e060dec441b35576fad7d65982dd76d2a4",
    "// Full name: soroban_env_common::compare::{impl Compare<&'_0 T, Clause0_Error> for C}::compare\n":
        "36a661d6b3d98604cea7a727c3d030a9678c587c8926c555d538c9e7dd89fb67",
    "// Full name: soroban_env_host::storage::{Storage}::check_supported_ledger_key_type\n":
        "0762cfcd0d838cbe9a0fce5e361c7a4c844a73fec26a7c53dbc2906b3e813e61",
    "\npub fn stellar_xdr::generated::ledger_key::{LedgerKey}::discriminant<":
        "16da4a47bce544f79a81ab9f9dee5480fea81387728c75c955bcc3210cdfe9ef",
    "// Full name: soroban_env_common::compare::{impl Compare<Vec<T>, Clause0_Error> for C}::compare\n":
        "ff7c1037c7055cb4ab473baef6fe873fc351707e1f834ab22c21d469e9a2368d",
    "// Full name: soroban_env_host::host::comparison::{impl Compare<ScVal, HostError> for Budget}::compare::{closure}\n":
        "6a0a5010489e71a3e7e466f11921beff654d441e5d26c859d89215feb6daa33c",
}
COMPARISONS = {
    "LedgerKey": "9e559e8e281b8a8a87b12fba1546c4111709ee0db42167b7982a4e5b89c6670c",
    "LedgerKeyAccount": "0acc876656b39806624062e60ea35871ebff991221385a3a2f82ff6e438bda7b",
    "LedgerKeyTrustLine": "98fdb5fb1f644e38a05b493758e46f36cec5e46fe5b1ee23ef9d059efd72e4a7",
    "LedgerKeyContractCode": "c7b7678e33fa349760adba4eac77cf3fe0e04d6b3caea452d15fbf10979aa158",
    "LedgerKeyContractData": "6cf705023df734b74f85fdb90521af34d319c4a7ed34f0d12bf405672d553d57",
    "ScAddress": "24c6bf800c9f3746930b9f05595d112234dec567abf6094a14765040d77301a2",
    "ScNonceKey": "37417269eb4544092147b2b0a251f235f775a3fc57c9bd71f902a5b20f4ba2e7",
    "ContractDataDurability": "1c33e07f5850f96e309e54fdaf2a12adb6983afce811910f454589dea9c474dc",
    "FixedSizeOrdType<'_0, T>": "51d7c593cbbffc24277e2c1bc697f1c94d314eddf9e594f68dfad85398f2fd21",
    "&'_0 [u8]": "bd8d96fabe4c3fe8a0b80d48cb294e9aee08c11ea1e4c3b9736472649d3e0b6b",
    "ScVec": "85e27e214dad6ee46c37227bef349c479638ba1de4d4f813f63158a255f0d83a",
    "ScMap": "5e6a75a623b850f655008fc2a00c7c5cb23d86ec02664a6854e22bde513d93d1",
    "ScMapEntry": "01840d509fe5e3182cb9de6d63beb688c7b5457dfa67e5028df6aae241e0e9a7",
    "ScVal": "86db2c1f9b016d35cad79597e71b9da4af24268b3d2d1aaee60634d10f0f8683",
}
COMPARE_MARKER = "// Full name: soroban_env_host::host::comparison::{impl Compare<%s, HostError> for Budget}::compare\n"
BODIES.update({COMPARE_MARKER % name: fingerprint for name, fingerprint in COMPARISONS.items()})

# XDR Ord is a derived implementation and opaque in this LLBC extraction.
# Pin the declarations used to interpret its variant and payload ordering.
XDR_ORDER_SOURCES = {
    "sc_address": "46c931fc65b9fced4f031d56bf11f8d24a4dc198f16d368eaa0f57598a25e09f",
    "ledger_entry_type": "e4eaef9fa0a0daeffb1b22bcdbe9bcfc3e9d4f968909575563972229bd2d6ff0",
    "ledger_key": "84e8f2b735833983b7d02450043116006f84e3f14d8737ed697a11187da4615f",
    "ledger_key_account": "cebef5cdc58db292c102e694742c80bb173cac8cf89febc0426aa2ae03432dfc",
    "ledger_key_trust_line": "e5d1433dfee268c6232d9193999afdb0ffc79359d15b7bb7cca63adb9c42837c",
    "ledger_key_contract_code": "aca5ebb34bf18c8a5c54023ee65490f2fc2781ccd5c8e0f9ebe2982a94f71706",
    "trust_line_asset": "afccb3fdd11db8ce9680522be55209433cb64470e3e229a9bf19498208c543cd",
    "alpha_num4": "e2501bdad563d66c18acdb0fa4167b76825147819da13a65595573c50f58bdb8",
    "alpha_num12": "cfd8bee30291c4b86088360b3b601173c374337a4fb4326fa278993452e32785",
    "public_key": "101be395d9c3938e812d09873c5d332547025d772180ab111e991237b1fe36f3",
    "muxed_ed25519_account": "a3c1171f3f1b6ce7992a264049428ea166ab7b5abb81f93b188a7d5791cbb9c2",
    "claimable_balance_id": "a20b72ee85967527b546c920723620868c70aca42d9c68cc3ef24f22c12704e4",
    "contract_data_durability": "128f224cf626a31d0a3c0aaf7ede9903aabbdc9bde66ac26ad540b4f7532b741",
    "contract_id": "b653bea72a087b230afe01312d36d18fb847d31dc54e1acdeaf11da4aa515952",
    "hash": "26fae68021c57e91cce0e57b2532d39e6aa938aa3bfc37e923f592acc3c5ab2d",
    "sc_val": "77daef57e352c8c5c1fd519df773e94d626c913643635b3b615e45bd3527ddd9",
    "sc_val_type": "5914b5e812803f3ca51d5c36a964a7010d5dc4a296f5d06b85dcb5b134e71076",
    "sc_nonce_key": "a78cc209954c07fad7bc25eb2c795e54a010835117b21042e4d0f3d990e5d109",
}
DEPTH_LIMITS = "soroban-env-host/src/budget/limits.rs"


def audit_map_lookup(llbc, pretty, lean, source):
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
    tags = {item["name"]: item["discriminant"]["Signed"] for item in enum["kind"]["Enum"]}
    tag_type, tag = tags[kind]
    comparison = bodies[COMPARE_MARKER % "FixedSizeOrdType<'_0, T>"]
    compare_kind, = re.findall(r"= ContractCostType::(\w+) \{", comparison)
    if (tag_type, int(tag)) != ("I32", 2) or compare_kind != "MemCmp":
        raise ValueError("unexpected map copy cost discriminant")
    compare_tag_type, compare_tag = tags[compare_kind]
    if (compare_tag_type, int(compare_tag)) != ("I32", 3):
        raise ValueError("unexpected native key comparison cost discriminant")
    comparison_sizes = {}
    for name in ("ScAddress", "ContractDataDurability", "ScVal", "ScMapEntry", "bool", "ScError", "ScNonceKey",
                 "u32", "i32", "u64", "i64", "TimePoint", "Duration",
                 "Int128Parts", "UInt128Parts", "Int256Parts", "UInt256Parts",
                 "LedgerKeyAccount", "LedgerKeyTrustLine", "LedgerKeyContractCode"):
        size, = re.findall(rf"fn impl_DeclaredSizeForMetering_for_{name}::DECLARED_SIZE\(\) -> u64"
                           r"\n\{[^}]*= const (\d+)u64", pretty)
        comparison_sizes[name] = int(size)
    depth, = re.findall(r"pub const DEFAULT_HOST_DEPTH_LIMIT: u32 = (\d+);",
                        (source / DEPTH_LIMITS).read_text())
    cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")).resolve()
    for name, fingerprint in XDR_ORDER_SOURCES.items():
        sources = list(cargo_home.glob(f"registry/src/*/stellar-xdr-28.0.0/src/generated/{name}.rs"))
        if not sources or any(sha256(path.read_bytes()).hexdigest() != fingerprint for path in sources):
            raise ValueError(f"unexpected Protocol 28 XDR order source: {name}")
    lean.write_text(
        "import SorobanLean.Host.BudgetDispatch\n\n"
        "namespace NativeStorageHas.MapLookupMir\nopen SorobanLean.Host.Budget\n\n"
        f"def kind : CostType := {tag}\ndef footprintSize : UInt64 := {footprint}\n"
        f"def storageSize : UInt64 := {storage}\ndef accessCount : UInt64 := {count}\n"
        f"def compareKind : CostType := {compare_tag}\n"
        f"def addressSize : UInt64 := {comparison_sizes['ScAddress']}\n"
        f"def durabilitySize : UInt64 := {comparison_sizes['ContractDataDurability']}\n"
        + "".join(f"def size{name} : UInt64 := {size}\n" for name, size in comparison_sizes.items()
                  if name not in ("ScAddress", "ContractDataDurability"))
        + f"def defaultDepth : Nat := {depth}\n"
        f"def searchInput (entrySize length : UInt64) : Option UInt64 :=\n"
        f"  some (satMul entrySize (UInt64.ofNat ({width} - length.toBitVec.clz.toNat + {extra})))\n\n"
        "end NativeStorageHas.MapLookupMir\n"
    )
    return {"body_sha256": BODIES, "llbc_sha256": sha256(llbc.read_bytes()).hexdigest(),
            "generated_lean_sha256": sha256(lean.read_bytes()).hexdigest(), "kind": kind,
            "footprint_size": int(footprint), "storage_size": int(storage), "access_count": int(count),
            "comparison_kind": compare_kind, "comparison_sizes": comparison_sizes,
            "default_depth": int(depth),
            "xdr_order_sources_sha256": XDR_ORDER_SOURCES}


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
    return audit_map_lookup(llbc, pretty, lean, source)
