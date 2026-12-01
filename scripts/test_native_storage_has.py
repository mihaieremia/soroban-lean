#!/usr/bin/env python3
"""Extract and verify Host storage presence and the instance value lookup."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from extract import ROOT, build_package, executable, install_external_models
from test_native_budget import (
    ENTRY as BUDGET, PROTOCOL_28_REVISION, PROTOCOL_28_SOURCE_HASHES as BUDGET_28_SOURCES,
    SOURCE_HASHES as BUDGET_30_SOURCES,
)
from storage_map_lookup import extract_map_lookup
from storage_admission import (
    extract_admission, extract_host_setup, extract_lazy_entry, extract_resource_inputs, extract_snapshot_clone,
    extract_storage_clone, extract_ttl,
)
from test_native_refcell_effects import CHARON_VERSION, RUST_TOOLCHAIN
from vm_arguments import extract_vm_arguments


NAME = "NativeStorageHas"
EXAMPLE = ROOT / "examples/native-storage-has"
HOST = "soroban-env-host/src/host.rs"
STORAGE = "soroban-env-host/src/storage.rs"
CONVERSION = "soroban-env-host/src/host/conversion.rs"
FRAME = "soroban-env-host/src/host/frame.rs"
DATA_HELPER = "soroban-env-host/src/host/data_helper.rs"
VAL = "soroban-env-common/src/val.rs"
STORAGE_TYPE = "soroban-env-common/src/storage_type.rs"
ABI = "soroban-env-common/env.json"
SOURCES = {
    HOST: "29dab11703256fe8fa58cf1f76556540325a8ca55beec6f75b75539d0d74f44e",
    STORAGE: "03831101eefc0fa9957ec690152f932aec42b3f9b7282e4a60da813dd756e3aa",
    "soroban-env-host/src/e2e_invoke.rs": "3ae8d07e58e898ec8144c5127bc3435427d45591fd72c04ca6fe747f66ea0de4",
    FRAME: "55fce1dfc160bdff39bb5ea7d9d57b8a7eb0edcc21d94b253544d7f0645e9221",
    DATA_HELPER: "24f431604013d735654eec72c0fec8e41ff4dd9b3e353dbc0a641450062fa64b",
    CONVERSION: "bccb03358f834c0558e7b077de23643c2a5cb2bbf13b427612c63c34a59a93f4",
    "soroban-env-host/src/host/metered_clone.rs": "e987eab2736380414d73d6d353743c42410751fac027630a9172fd6e812c1469",
    BUDGET: BUDGET_30_SOURCES[BUDGET],
    "soroban-env-host/src/host/metered_map.rs": "f81c4b76b8487f4f6d849751cd26353bf8778ecf0916266cf2e5fb09fd2e5b5c",
    "soroban-env-host/src/host/error.rs": "6d4fa87584f3dc60588f83ac2bc359f8b89f6ca2b89b6bbfc34a32f854155faa",
    STORAGE_TYPE: "056d61661c117c628f61dbc1307aa76a72254c69be680d9508f9e5598a977bc0",
    VAL: "c236111a028b7dcde91dfc1e816ed22f5eabe94b95499d03fccf089a73b6ef8e",
    "soroban-env-common/src/error.rs": "efd9f516f411d55dd01a22e33f3418068d82c715290382e98a5cba4f58bdc46e",
    ABI: "1d923c53304031a6d77a5f1a555f6aca75f91a123eb1f82e53f8dbf0d2efe534",
}
PROTOCOL_28_SOURCES = {
    **SOURCES,
    HOST: "c1ea964df761be15b32de4842809df069209b4190cb6d53871cc47afed1ddd3c",
    STORAGE: "0a994c02aad9e62b1deb94f4c59d84a1611d138a44a11791e4afeaf75067ba40",
    CONVERSION: "f37900ebd42eec74d4bed2303c6d031799d42eca21f392ffb66ae376064c3af0",
    "soroban-env-host/src/host/declared_size.rs": "9d4398a093cbe85806ce7b327b8837502c229fde3051ff303176255f822071f0",
    "soroban-env-host/src/host_object.rs": "8926312be0368c0fe503793a233cfef2782991f84936befd6dfb9844bff93e40",
    "soroban-env-host/src/vm.rs": "dcaa075b50bb4aa900ef1dec78a715fcdcb2e189f80d61a85cc03aa9d5676ae0",
    "soroban-env-host/src/crypto/mod.rs": "5446e1a0a53ab30f83b89b632d7022b7551db3645607b5cb402ea0924d5a3281",
    "soroban-env-host/src/host/prng.rs": "eeed1bff44661301241a4bd31c87705cc202eb8efd829763646947091bb6de39",
    "soroban-env-host/src/host/metered_vector.rs": "01cb08e2b689a539d06d23518fb7f6507be48677e3b30919cd28151d8dd78da5",
    "soroban-env-host/src/host/comparison.rs": "58acd6130f38aa371d8bb78c7780314a1c3afdc05ee6b8fbe9e0ca19f3003382",
    "soroban-env-common/src/compare.rs": "a61b9a80f87ee4b47ec8fb731fe2352ab4152941de87c0c3a4d4d032fa2f155e",
    "soroban-env-host/src/budget/limits.rs": "0080964f53ec49d2df64306354887cc5565b2628584e64548126a4b95e2eca1e",
    "soroban-env-host/src/ledger_info.rs": "5a7d202b945c0e639624746f926040eb873f640217652d55fb68fbc5acfb1f4c",
    "soroban-env-host/src/host/ledger_info_helper.rs": "9144a723b7119e868776cb21260b2f44ce286bc6a6485ada29c6133fc71e33ae",
    BUDGET: BUDGET_28_SOURCES[BUDGET],
    ABI: "70c8268ae8b09cda232cebfbc46196fb63edeb82e6b8959d4dffc32116a9618d",
}
OPAQUE = (
    "core::cell", "crate::host", "crate::budget", "crate::storage::_::decorate_storage_error",
    "stellar_xdr::generated::sc_val::ScVal", "crate::storage::_::from_instance_xdr",
    "stellar_xdr::generated::sc_contract_instance::ScContractInstance",
)
LOOKUP_METHODS = {
    "storage.Footprint.enforce_access": "Footprint",
    "storage.Storage.check_supported_ledger_key_type": "Storage",
    "storage.Storage.prepare_read_only_access": "Storage",
    "storage.Storage.try_get_host_ledger_entry": "Storage",
    "storage.Storage.has": "Storage",
}
KEY_METHODS = (
    "storage_key_for_address", "storage_key_from_scval", "storage_key_from_val",
)
INSTANCE_METHODS = {
    "host.frame.Host.maybe_init_instance_storage": (FRAME, "host::frame::{Host}::maybe_init_instance_storage"),
    "host.data_helper.Host.with_instance_storage": (DATA_HELPER, "host::data_helper::{Host}::with_instance_storage"),
    "host.Host.native_has_contract_data": (HOST, "host::{Host}::native_has_contract_data"),
    "host.Host.native_get_instance_data": (HOST, "host::{Host}::native_get_instance_data"),
    "host.frame.Host.native_with_current_context_mut": (FRAME, "host::frame::{Host}::native_with_current_context_mut"),
}
ABI_METHODS = {
    "soroban_env_common.val.Val.from_bool": (VAL, "val::{Val}::from_bool"),
    "soroban_env_common.val.Val.from_body_and_tag": (VAL, "val::{Val}::from_body_and_tag"),
    "stellar_xdr.generated.contract_data_durability.ContractDataDurability.Insts.CoreConvertTryFromStorageTypeError.try_from": (
        STORAGE_TYPE, "storage_type::{impl TryFrom<StorageType, Error> for ContractDataDurability}::try_from"
    ),
}
XDR_ENUMS = {
    "sc_error_type": ("ScErrorType", "91693bd388dcb8647f7c15b2005f4b002e918b2401869c44f3ca7dc4a7c03588"),
    "sc_error_code": ("ScErrorCode", "18c4a7e43d080464a9c2f87726af3a466a1e43f92fc3bf9a1a2027bc76ed4e0e"),
}
THEOREMS = tuple(f"{NAME}.Bridge.{theorem}" for theorem in (
    "enforce_access_matches", "permit_read_on_declared", "supported_key_matches", "prepare_read_matches", "lookup_matches",
    "has_matches", "denied_before_map", "initialized_slot", "missing_slot_is_internal_error",
    "storage_key_for_address_matches", "storage_key_from_scval_matches",
    "storage_key_from_val_matches", "durable_key_then_has_matches",
    "context_stack_apply_matches", "context_stack_writes_only_top",
    "initialize_instance_matches", "instance_read_callback_matches", "with_instance_storage_matches",
    "instance_presence_kernel_matches", "instance_presence_matches",
    "instance_value_kernel_matches", "instance_get_matches",
    "bool_val_matches", "presence_import_matches",
))


def digest(data):
    return sha256(data).hexdigest()


def archive(host, revision, source, sources):
    source.mkdir(parents=True)
    with tempfile.TemporaryFile() as stream:
        subprocess.run(["git", "-C", host.resolve(), "archive", revision], stdout=stream, check=True)
        stream.seek(0)
        subprocess.run(["tar", "-xf", "-", "-C", source], stdin=stream, check=True)
    for path, expected in sources.items():
        if digest((source / path).read_bytes()) != expected:
            raise ValueError(f"unexpected pinned storage source: {path}")
    exports = json.loads((source / ABI).read_bytes())
    (module, fn), = ((module, fn) for module in exports["modules"] for fn in module["functions"]
                      if fn["name"] == "has_contract_data")
    signature = (module["export"], fn["export"], [arg["type"] for arg in fn["args"]], fn["return"])
    if signature != ("l", "0", ["Val", "StorageType"], "Bool"):
        raise ValueError(f"unexpected has_contract_data ABI: {signature}")
    (module, fn), = ((module, fn) for module in exports["modules"] for fn in module["functions"]
                     if fn["name"] == "get_contract_data")
    signature = (module["export"], fn["export"], [arg["type"] for arg in fn["args"]], fn["return"])
    if signature != ("l", "1", ["Val", "StorageType"], "Val"):
        raise ValueError(f"unexpected get_contract_data ABI: {signature}")
    host_file = source / HOST
    original = host_file.read_bytes()
    body, = re.findall(rb"(?ms)^    fn has_contract_data\(.*?^    \}", original)
    if b"self.try_borrow_storage_mut()?.has(&key, self, Some(k))?" not in body or b"with_instance_storage" not in body:
        raise ValueError("has_contract_data no longer dispatches to the pinned storage routes")
    callback, = re.findall(rb"(?m)^ +self\.with_instance_storage\(\|s\| ([^\r\n]+)\)\?$", body)
    lookup = b"s.map.get(&k, self)"
    if callback != b"Ok(" + lookup + b"?.is_some())":
        raise ValueError("has_contract_data instance presence callback drifted")
    # Move the pinned body to an inherent method and factor its instance lookup
    # into a typed helper. The helper is opaque to Aeneas because the metered
    # Val comparator otherwise pulls in the trait dictionary's recursive cycle.
    projected = body.replace(b"fn has_contract_data(", b"fn native_has_contract_data(", 1).replace(
        lookup, b"native_instance_storage_lookup(s, &k, self)", 1
    )
    get_body, = re.findall(rb"(?ms)^    fn get_contract_data\(.*?^    \}", original)
    instance_get, = re.findall(
        rb"(?ms)^            StorageType::Instance => (self\.with_instance_storage\(\|s\| \{.*?^            \}\)),",
        get_body,
    )
    get_lookup = b"s.map\n                    .get(&k, self)"
    if instance_get.count(get_lookup) != 1 or b"ScErrorCode::MissingValue" not in instance_get:
        raise ValueError("get_contract_data instance value callback drifted")
    projected_get = (
        b"    fn native_get_instance_data(&self, k: Val) -> Result<Val, HostError> {\n        "
        + instance_get.replace(get_lookup, b"native_instance_storage_lookup(s, &k, self)")
        + b"\n    }"
    )
    harness = (
        b"\n#[allow(dead_code)]\n"
        b"fn native_instance_storage_lookup<'a>(\n"
        b"    values: &'a crate::storage::InstanceStorageMap,\n"
        b"    key: &Val,\n"
        b"    env: &Host,\n"
        b") -> Result<Option<&'a Val>, HostError> {\n"
        b"    values.map.get(key, env)\n"
        b"}\n\nimpl Host {\n    #[allow(dead_code)]\n"
        + projected
        + b"\n\n    #[allow(dead_code)]\n"
        + projected_get
        + b"\n}\n"
    )
    host_file.write_bytes(original + harness)
    frame_file = source / FRAME
    frames = frame_file.read_bytes()
    context_body, = re.findall(rb"(?ms)^    pub\(super\) fn with_current_context_mut<.*?^    \}", frames)
    stack_borrow = b"self.0.context_stack.try_borrow_mut()"
    if context_body.count(stack_borrow) != 1 or b"context_guard.last_mut()" not in context_body:
        raise ValueError("with_current_context_mut no longer selects the top of the borrowed stack")
    signature = b"with_current_context_mut<F, U>(&self, f: F)"
    if context_body.count(signature) != 1:
        raise ValueError("with_current_context_mut signature drifted")
    projected_context = context_body.replace(signature,
        b"native_with_current_context_mut<F, U>(&self, stack: &std::cell::RefCell<Vec<Context>>, f: F)"
    ).replace(stack_borrow, b"stack.try_borrow_mut()")
    # Keep the mutable loan out of the empty branch at the Aeneas join.
    selected, = re.findall(rb"(?ms)^        if let Some\(context\) = context_guard\.last_mut\(\) \{\n"
                            rb"            f\(context\)\n        \} else \{\n(.*?)^        \}", projected_context)
    if selected.count(b"            Err(self.err(") != 1 or not selected.endswith(b"            ))\n"):
        raise ValueError("with_current_context_mut empty-stack branch drifted")
    projected_context = re.sub(
        rb"(?ms)^        if let Some\(context\) = context_guard\.last_mut\(\) \{.*?^        \}$",
        b"        let Some(context) = context_guard.last_mut() else {\n"
        + selected.replace(b"            Err", b"            return Err", 1)[:-1] + b";\n"
        + b"        };\n        f(context)", projected_context, count=1,
    )
    frame_file.write_bytes(frames + b"\nimpl Host {\n    #[allow(dead_code)]\n" + projected_context + b"\n}\n")
    return digest(body), {"callback_sha256": digest(callback), "projection_sha256": digest(harness)}, {
        "dispatch_body_sha256": digest(get_body), "instance_arm_sha256": digest(instance_get),
        "projection_sha256": digest(projected_get),
    }, {"body_sha256": digest(context_body), "projection_sha256": digest(projected_context)}


def verify_translation(translation, pretty_llbc, xdr_version):
    functions = {item["lean_name"]: item for item in translation["functions"]}
    bodies = {}
    methods = {
        method: (STORAGE, f"storage::{{{owner}}}::{method.rsplit('.', 1)[1]}")
        for method, owner in LOOKUP_METHODS.items()
    } | {
        f"host.conversion.Host.{method}": (CONVERSION, f"host::conversion::{{Host}}::{method}")
        for method in KEY_METHODS
    } | INSTANCE_METHODS
    for method, (source, rust_path) in (methods | ABI_METHODS).items():
        item = functions.get(f"{NAME}.Code.{method}")
        local = method in methods
        if not item or item["is_local"] != local or item["is_opaque"] or item["source"]["file"] != source:
            raise ValueError(f"native storage method was not translated: {method}")
        crate = "soroban_env_host" if local else "soroban_env_common"
        raw_name = f"{crate}::{rust_path}"
        marker = f"// Full name: {raw_name}\n"
        body, close, _ = pretty_llbc.partition(marker)[2].partition("\n}\n")
        if not close or pretty_llbc.count(marker) != 1:
            raise ValueError(f"native storage LLBC body is missing: {raw_name}")
        bodies[raw_name] = digest((body + close).encode())

    types = {item["lean_name"]: item for item in translation["types"]}
    xdr_sources = {}
    for module, (enum, expected) in XDR_ENUMS.items():
        item = types.get(f"{NAME}.Code.stellar_xdr.generated.{module}.{enum}")
        if not item or "External" in item["lean_file"]:
            raise ValueError(f"native XDR enum was not translated: {enum}")
        path = Path(item["source"]["file"])
        suffix = f"stellar-xdr-{xdr_version}/src/generated/{module}.rs"
        if not path.as_posix().endswith(f"/{suffix}"):
            raise ValueError(f"unexpected XDR enum source: {enum}")
        if path.is_relative_to("/cargo/registry/src"):
            cargo_home = Path(os.environ.get("CARGO_HOME", Path.home() / ".cargo")).resolve()
            path = cargo_home / path.relative_to("/cargo")
        if digest(path.read_bytes()) != expected:
            raise ValueError(f"unexpected pinned XDR enum hash: {enum}")
        xdr_sources[suffix] = expected
    return bodies, xdr_sources


def normalize_generated_functions(path):
    """Repair namespace shadowing and mutable-reference result projections."""
    source = path.read_text()
    original = digest(source.encode())
    for method, binder, fresh, count in (
        ("storage.Footprint.enforce_access", "budget", "meter", 2),
        ("storage.Storage.prepare_read_only_access", "host", "env", 2),
        ("storage.Storage.try_get_host_ledger_entry", "host", "env", 3),
        ("storage.Storage.has", "host", "env", 3),
    ):
        pattern = rf"\ndef {re.escape(method)}\n(.*?)(?=\n/--|\nend {NAME}\.Code)"
        block = re.search(pattern, source, re.DOTALL)
        if block is None:
            raise ValueError(f"missing generated function for binder normalization: {method}")
        body, replaced = re.subn(rf"(?<![.\w]){binder}(?![.\w])", fresh, block[1])
        if replaced != count:
            raise ValueError(f"generated binder references drifted: {method}")
        source = source[:block.start(1)] + body + source[block.end(1):]
    # The translated call_once already returns its mutated Context. Preserve
    # that pair in the corresponding FnOnce dictionary's result type.
    callback = (
        "(host.data_helper.Host.with_instance_storage.closure F U) host.frame.Context\n"
        "  (core.result.Result U host.error.HostError) := {"
    )
    if source.count(callback) != 1:
        raise ValueError("generated instance-storage FnOnce dictionary shape drifted")
    source = source.replace(callback, callback.replace("HostError)", "HostError × host.frame.Context)"))
    stack_callback = (
        "core.ops.function.FnOnce F host.frame.Context (core.result.Result U\n"
        "  host.error.HostError)) (self : host.Host)\n"
        "  (stack : core.cell.RefCell"
    )
    if source.count(stack_callback) != 1:
        raise ValueError("generated context-stack FnOnce signature drifted")
    source = source.replace(stack_callback, stack_callback.replace("HostError)", "HostError × host.frame.Context)"))
    # The shared Try model projects RefMut to its referent. The generated
    # branches discard the region writeback, leaving just the ControlFlow.
    branches = "let (cf2, _) ← core.result.Result.Insts.CoreOpsTry.branch r2"
    if source.count(branches) != 2:
        raise ValueError("generated durable storage borrow branches drifted")
    source = source.replace(branches, branches.replace("(cf2, _)", "cf2"))
    # Qualify the Rust primitive so it does not resolve to the nearby Val wrapper.
    bool_input = "def soroban_env_common.val.Val.from_bool\n  (b : Bool)"
    if source.count(bool_input) != 1:
        raise ValueError("generated Val.from_bool signature drifted")
    source = source.replace(bool_input, bool_input.replace("(b : Bool)", "(b : _root_.Bool)"))
    path.write_text(source)
    return {"original_sha256": original, "compiled_sha256": digest(source.encode())}


KEY_ALLOCATION_ENTRY = b"""
#[allow(dead_code)]
pub(crate) fn native_storage_key_allocation(
    key: crate::xdr::LedgerKey,
    host: &Host,
) -> Result<std::rc::Rc<crate::xdr::LedgerKey>, HostError> {
    <std::rc::Rc<crate::xdr::LedgerKey> as crate::host::metered_clone::MeteredAlloc<crate::xdr::LedgerKey>>::metered_new(key, host)
}
"""
# Includes the early return before Rc creation and the disabled release debug check.
KEY_ALLOCATION_BODIES = {
    "host::native_storage_key_allocation": "8c4289256c5eddacfa6ecb9daad27c6e2aaa3711831db55a2233298898c5781f",
    "host::metered_clone::{impl MeteredAlloc<T> for Rc<T>}::metered_new":
        "acc40b2c571c8a03c1b329790f9851ee74b5d34ff8ab31356bdc23ff43e9e7d3",
    "host::metered_clone::charge_heap_alloc": "086ca4c396ca759b85f5f8a4f14cc9617da4babc4f98c177770b09191a6055b8",
    "host::declared_size::{impl DeclaredSizeForMetering for LedgerKey}::DECLARED_SIZE\npub fn":
        "58a621f9847f56c7e315d393235f37b4b0e151f63426ee4c7d7fef8e3a0c0aef",
}


def extract_key_allocation(source, output, charon, revision):
    # The presence extraction abstracts the allocator. Extract it separately with
    # release debug assertions disabled and check the forwarded charge.
    with (source / HOST).open("ab") as host_file:
        host_file.write(KEY_ALLOCATION_ENTRY)
    llbc = output / "key-allocation.llbc"
    command = [charon, "cargo", "--preset=aeneas", "--precise-drops", "--inline-anon-consts",
               "--sysroot", "default", "--dest-file", llbc,
               "--start-from", "crate::host::native_storage_key_allocation"]
    for item in ("metered_clone::charge_heap_alloc", "metered_clone::_::metered_new", "declared_size"):
        command.extend(("--include", f"crate::host::{item}"))
    for item in ("crate::budget", "crate::host::Host", "crate::host::error::DebugInfo"):
        command.extend(("--opaque", item))
    command.extend(("--", "-p", "soroban-env-host", "--lib", "--locked", "--release"))
    with (output / "key-allocation-charon.log").open("w") as log:
        subprocess.run(command, cwd=source, check=True, env={**os.environ, "GIT_REVISION": revision},
                       stdout=log, stderr=subprocess.STDOUT)
    pretty = subprocess.check_output(
        [charon, "pretty-print", "--include-safety", "--hide-storage-statements", llbc], text=True,
    )
    (output / "key-allocation.llbc.txt").write_text(pretty)
    return audit_key_allocation(source, output)


def audit_key_allocation(source, output):
    llbc = output / "key-allocation.llbc"
    allocation_llbc = json.loads(llbc.read_bytes())
    if allocation_llbc["has_errors"]:
        raise ValueError("Charon reported errors in the storage key allocation LLBC")
    pretty = (output / "key-allocation.llbc.txt").read_text()
    bodies = {}
    for method, expected in KEY_ALLOCATION_BODIES.items():
        marker = f"// Full name: soroban_env_host::{method}" + ("" if "\n" in method else "\n")
        body, close, _ = pretty.partition(marker)[2].partition("\n}\n")
        if not close or pretty.count(marker) != 1 or digest((marker + body + close).encode()) != expected:
            raise ValueError(f"reviewed storage allocation body drifted: {method}")
        bodies[method] = body
    size_body = next(body for method, body in bodies.items() if "::DECLARED_SIZE" in method)
    declared_size, = re.findall(r"= const (\d+)u64", size_body)
    allocator = next(body for method, body in bodies.items() if method.endswith("::metered_new"))
    elements, = re.findall(r"charge_heap_alloc[^\n]*\(const (\d+)u64,", allocator)
    heap = bodies["host::metered_clone::charge_heap_alloc"]
    kind, = re.findall(r"= ContractCostType::(\w+) \{", heap)
    enum_name = [{"Ident": [part, 0]} for part in
                 ("stellar_xdr", "generated", "contract_cost_type", "ContractCostType")]
    enum, = (item for item in allocation_llbc["translated"]["type_decls"]
             if item and item["item_meta"]["name"] == enum_name)
    variant, = (item for item in enum["kind"]["Enum"] if item["name"] == kind)
    tag_type, discriminant = variant["discriminant"]["Signed"]
    if kind != "MemAlloc" or tag_type != "I32" or int(discriminant) != 1:
        raise ValueError("unexpected storage allocator charge kind")
    iterations, = re.findall(
        r"(?m)^    pub fn charge\(&self, ty: ContractCostType, input: Option<u64>\) -> Result<\(\), HostError> \{\n"
        r"        self\.0\.try_borrow_mut_or_err\(\)\?\.charge\(ty, (\d+), input\)\n    \}",
        (source / BUDGET).read_text(),
    )
    model = output / "proof" / NAME / "KeyAllocationMir.lean"
    model.write_text(
        "import SorobanLean.Host.BudgetDispatch\n\n"
        "namespace NativeStorageHas.KeyAllocationMir\nopen SorobanLean.Host.Budget\n\n"
        f"def kind : CostType := {discriminant}\ndef iterations : UInt64 := {iterations}\n"
        f"def input : Option UInt64 := some (satMul {elements} {declared_size})\n\n"
        "end NativeStorageHas.KeyAllocationMir\n"
    )
    return {"body_sha256": KEY_ALLOCATION_BODIES, "llbc_sha256": digest(llbc.read_bytes()),
            "generated_lean_sha256": digest(model.read_bytes()), "kind": kind, "elements": int(elements),
            "cost_discriminant": int(discriminant), "declared_size": int(declared_size),
            "iterations": int(iterations)}


def scope_protocol_28_proof(proof):
    """Keep this extraction's Rust projections separate from NativeBudget."""
    scope = "NativeStorageProtocol28"
    directory = proof / NAME
    files = ("Code/TypesExternal.lean", "Code/Types.lean", "Code/FunsExternal.lean",
             "Code/Funs.lean", "Bridge.lean", "KeyAllocationMir.lean", "MapLookupMir.lean",
             "MapLookup.lean", "ScValCompare.lean", "AdmissionMir.lean", "StorageAdmission.lean",
             "StorageMutation.lean", "LazyEntryMir.lean", "LazyEntry.lean", "StorageClone.lean",
             "ResourceXdr.lean", "HostSetup.lean")
    hashes = {}
    for filename in files:
        path = directory / filename
        source = path.read_text()
        # Aeneas generates root-level discriminant instances from the last
        # component of the enum name. Keep the Rust provenance names intact.
        source = re.sub(r"(?<!::)\bScError(Type|Code)\b", r"StorageScError\1", source)
        header = list(re.finditer(
            r"(?m)^(?:@\[expose\] public section|noncomputable section|(?:public )?import .+)\n", source
        ))[-1].end()
        source = source[:header] + f"\nnamespace {scope}\n" + source[header:] + f"\nend {scope}\n"
        path.write_text(source)
        hashes[filename] = digest(source.encode())
    return scope, hashes


def check(args):
    output = args.output.resolve()
    if output.exists() and (not output.is_dir() or any(output.iterdir())):
        raise ValueError(f"choose an empty output directory: {output}")
    protocol = args.protocol
    if protocol == 28:
        revision, sources = PROTOCOL_28_REVISION, PROTOCOL_28_SOURCES
    else:
        inventory = json.loads((ROOT / "coverage/protocol-30.json").read_text())
        revision, sources = inventory["host_revision"], SOURCES
    source = output / "source"
    host_dispatch_digest, instance_callback, instance_get, context_stack = archive(
        args.host, revision, source, sources
    )
    charon = executable(args.charon, "charon")
    aeneas = executable(args.aeneas, "aeneas")
    if subprocess.check_output([charon, "version"], text=True).strip() != CHARON_VERSION:
        raise ValueError(f"use Charon {CHARON_VERSION}")
    if subprocess.check_output([charon, "toolchain-version"], text=True).strip() != RUST_TOOLCHAIN:
        raise ValueError(f"use Rust {RUST_TOOLCHAIN}")

    llbc = output / "storage.llbc"
    command = [charon, "cargo", "--preset=aeneas", "--precise-drops", "--inline-anon-consts", "--sysroot", "default",
               "--dest-file", llbc, "--start-from", "crate::host::Host::native_has_contract_data",
               "--start-from", "crate::host::Host::native_get_instance_data",
               "--start-from", "crate::host::Host::native_with_current_context_mut",
               "--include", "crate::host::_::native_has_contract_data",
               "--include", "crate::host::_::native_get_instance_data",
               "--include", "soroban_env_common::storage_type", "--include", "soroban_env_common::val"]
    for item in OPAQUE:
        command.extend(("--opaque", item))
    for method in KEY_METHODS:
        command.extend(("--include", f"crate::host::conversion::_::{method}"))
    for method in ("data_helper::_::with_instance_storage", "frame::_::maybe_init_instance_storage",
                   "frame::_::native_with_current_context_mut", "frame::Context"):
        command.extend(("--include", f"crate::host::{method}"))
    command.extend(("--", "-p", "soroban-env-host", "--lib", "--locked"))
    with (output / "charon.log").open("w") as log:
        subprocess.run(command, cwd=source, check=True, env={**os.environ, "GIT_REVISION": revision},
                       stdout=log, stderr=subprocess.STDOUT)
    if json.loads(llbc.read_bytes())["has_errors"]:
        raise ValueError("Charon reported errors in the storage LLBC")
    pretty = subprocess.check_output([charon, "pretty-print", "--include-safety",
                                      "--hide-storage-statements", llbc], text=True)
    (output / "storage.llbc.txt").write_text(pretty)

    proof = output / "proof"
    proof.mkdir()
    code = proof / NAME / "Code"
    with (output / "aeneas.log").open("w") as log:
        subprocess.run([aeneas, "-backend", "lean", "-eval-drops", "-dest", proof,
                        "-subdir", f"{NAME}/Code", "-namespace", f"{NAME}.Code", "-split-files",
                        "-emit-json", "-abort-on-error", llbc], cwd=source, check=True,
                       stdout=log, stderr=subprocess.STDOUT)
    translation_file = proof / "translation.json"
    translation = json.loads(translation_file.read_bytes())
    bodies, xdr_sources = verify_translation(translation, pretty, f"{protocol}.0.0")
    normalization = normalize_generated_functions(code / "Funs.lean")
    missing, models = install_external_models(code, EXAMPLE / "SourceModels")
    if missing:
        raise ValueError(f"unmodeled storage extraction interfaces: {missing}")
    types_text = (code / "Types.lean").read_text()
    if "| Recording : storage.FootprintMode" in types_text or "| Enforcing : storage.FootprintMode" not in types_text:
        raise ValueError("storage extraction must use the enforcing-only host configuration")
    bridge = proof / NAME / "Bridge.lean"
    shutil.copyfile(EXAMPLE / "Bridge.lean", bridge)
    build_package(argparse.Namespace(name=NAME, aeneas_library=args.aeneas_library), proof)
    allocation = extract_key_allocation(source, output, charon, revision) if protocol == 28 else None
    allocation_import = ""
    theorems = THEOREMS
    if allocation:
        map_lookup = extract_map_lookup(source, output, charon, revision, EXAMPLE / "MapLookup.rs",
                                        proof / NAME / "MapLookupMir.lean")
        admission = extract_admission(source, output, charon, revision, proof / NAME / "AdmissionMir.lean")
        ttl = extract_ttl(source, output, charon, revision)
        lazy_entry = extract_lazy_entry(source, output, charon, revision, proof / NAME / "LazyEntryMir.lean")
        storage_clone = extract_storage_clone(source, output, charon, revision)
        snapshot_clone = extract_snapshot_clone(source, output, charon, revision)
        resource_inputs = extract_resource_inputs(source, output, charon, revision)
        host_setup = extract_host_setup(source, output, charon, revision)
        vm_arguments = extract_vm_arguments(source, output, charon, aeneas, revision)
        for module in ("MapLookup.lean", "ScValCompare.lean", "StorageAdmission.lean", "StorageMutation.lean",
                       "LazyEntry.lean", "StorageClone.lean", "ResourceXdr.lean", "HostSetup.lean"):
            shutil.copyfile(EXAMPLE / module, proof / NAME / module)
        allocation_import = f"import {NAME}.StorageClone\nimport {NAME}.HostSetup\n"
        scope, scoped_sources = scope_protocol_28_proof(proof)
        theorems += tuple(f"{NAME}.MapLookup.{name}" for name in (
            "search_error_skips_comparison", "comparison_result_skips_hit", "hit_error_precedes_entry_read",
            "midpoint_error_stops_search", "search_visits_in_range", "search_matches_pure",
            "keyed_search_error_skips_comparison", "keyed_comparison_error_skips_hit",
            "search_range_success_finds_target", "search_locates_key", "keyed_success_reads_target",
            "unsupported_probe_is_uncharged", "address_charge_error_stops_comparison",
            "scval_comparison_error_skips_durability", "durability_charge_error_is_returned",
            "contract_data_comparison_success", "account_data_comparison_success",
            "data_with_owner_order_comparison_success", "fixed_ledger_comparison_charges_declared_size",
            "fixed_ledger_comparison_cross_variant_is_free", "fixed_ledger_comparison_success",
            "fixed_ledger_key_fields_injective",
        ))
        theorems += tuple(f"{NAME}.ScValCompare.{name}" for name in (
            "projected_comparison_uses_decoded_values", "depth_exhaustion_precedes_comparison",
            "vector_copy_failure_precedes_elements", "map_copy_failure_precedes_entries",
            "element_error_precedes_tail", "compare_value_success", "compare_items_success",
            "decode_storage_instance_marker", "decode_storage_nonce",
            "projected_nonce_comparison", "projected_instance_marker_comparison",
            "key_scval_comparison_success", "projected_key_comparison_success",
            "owned_data_key_order_success", "owned_data_key_equal_identifies_key",
            "contract_data_equal_identifies_key", "ledger_comparison_success", "ledger_order_key_injective",
        ))
        theorems += tuple(f"{NAME}.StorageAdmission.{name}" for name in (
            "clone_initial_snapshot_preserves_rows",
            "build_minimum_ttl_overflow", "build_with_minimum_ttl_success",
            "restored_index_out_of_bounds", "resource_decode_failure_precedes_restored_keys",
            "restored_key_failure_preserves_meter", "metered_xdr_success", "prepare_resources_success",
            "count_mismatch_stops_before_ledger", "insert_found_replaces_row",
            "insert_success_search", "insert_success_replaces_ordered_row",
            "insert_success_keys", "insert_success_chain", "build_success_layout",
            "admit_entry_preserves_input", "build_success_inputs", "build_success_contains_distinct_input",
            "absent_slot_is_admitted", "expired_durable_slot_rejected",
            "live_durable_slot_preserves_lazy_bytes_and_ttl", "absent_slot_with_ttl_is_rejected",
        ))
        theorems += tuple(f"{NAME}.ResourceXdr.{name}" for name in (
            "decoded_resources_bypass_projection", "decode_of_reads_resources", "decode_declared_resources", "decoded_resources_are_canonical",
        ))
        theorems += tuple(f"{NAME}.HostSetup.{name}" for name in (
            "invalid_seed_precedes_hash", "seed_hash_failure_skips_installation",
            "function_failure_precedes_source_and_dispatch", "prepared_dispatch_uses_decoded_inputs",
            "collected_authorizations_in_order", "authorization_decode_failure_precedes_function",
        ))
        theorems += tuple(f"{NAME}.StorageMutation.{name}" for name in (
            "failed_insert_preserves_rows", "put_denial_precedes_allocation",
            "put_value_success_replaces_ordered_row", "failed_put_preserves_rows",
            "put_allocation_failure_precedes_insert", "ttl_application_never_shortens",
            "ttl_invalid_threshold_precedes_reads", "ttl_read_failure_preserves_rows",
            "ttl_expired_precedes_deadline_calculation", "persistent_ttl_after_live_read",
            "read_ttl_success_reads_ordered_row", "persistent_ttl_success_reads_and_checks",
            "checked_deadline_value",
            "persistent_ttl_clamps_and_reuses_read_payload",
            "persistent_ttl_overflow_precedes_threshold",
        ))
        theorems += tuple(f"{NAME}.LazyEntry.{name}" for name in (
            "cached_read_skips_decode_and_key_check", "deser_failure_precedes_decode_allocation_and_key_check",
            "invalid_xdr_precedes_allocation_and_key_check", "allocation_failure_keeps_uncached_entry",
            "fresh_key_mismatch_follows_memoization", "fresh_key_success_memoizes",
        ))
        theorems += tuple(f"{NAME}.StorageClone.{name}" for name in (
            "ledger_key_header_failure_precedes_substructure", "fixed_ledger_key_clone_charges_header",
            "contract_data_ledger_key_clone_uses_scval",
            "key_address_copy_failure_precedes_scval", "entry_copy_failure_precedes_substructure",
        ))
        theorems = tuple(f"{scope}.{name}" for name in theorems)
        allocation_import += "import SorobanLean.Host.NativeDispatchArguments\n"
        theorems += tuple(f"SorobanLean.Host.NativeDispatchArguments.{name}" for name in (
            "absolute_word_roundtrip", "projected_object_sdk_lookup", "translated_object_sdk_lookup",
            "vm_arguments_rejection_skips_sdk", "vm_entry_charge_failure",
        ))
    target = proof / f"{NAME}.lean"
    target.write_text(allocation_import + f"import {NAME}.Bridge\nimport SorobanLean.ProofAudit\n\n" +
                      "".join(f"#audit_soroban_theorem {name}\n" for name in theorems))
    subprocess.run(["lake", "build"], cwd=proof, check=True)

    report = {
        "scope": "normalized-host-presence-import-and-instance-value-under-projected-inputs",
        "protocol": protocol,
        "host_revision": revision,
        "upstream_sources_sha256": sources,
        "host_dispatch_body_sha256": host_dispatch_digest,
        "instance_presence_callback_projection": instance_callback,
        "instance_value_callback_projection": instance_get,
        "context_stack_projection": context_stack,
        "pinned_xdr_sources_sha256": xdr_sources,
        "native_bodies_sha256": bodies,
        "opaque_items": OPAQUE,
        "external_models_sha256": models,
        "generated_lean_normalization": normalization,
        "llbc_sha256": digest(llbc.read_bytes()),
        "translation_sha256": digest(translation_file.read_bytes()),
        "bridge_sha256": digest(bridge.read_bytes()),
        "checked_theorems": theorems,
        "assumptions": [
            "metered map results and budget effects are supplied for the selected key",
            "storage ScVal conversion, current contract ID, and key allocation charge supply their results",
            "the current-context borrow and decoded instance map supply their results",
            "the separate context-stack projection supplies a live RefCell and models its Rust library operations",
            "the durable storage borrow supplies the projected guard and lookup responses",
            "VmCaller is projected as an unchanged token",
            "live Rc referents, with reference-count effects abstracted",
            "diagnostic callback and non-payload HostError fields are abstracted",
        ],
        "host_boundary": "The pinned l/0 body is copied to an inherent method in the extraction archive. "
        "The instance arm of l/1 is copied to a separate inherent method. "
        "Both instance branches use the same opaque typed map lookup helper. "
        "The context-stack accessor takes a projected RefCell and returns early on an empty stack for Aeneas. "
        "The theorems cover all three presence routes, short-circuiting, native Bool packing, "
        "and the instance value or its precise missing-value error. "
        "The native VM dispatcher, borrow lifecycles, and dynamic cost schedule remain separate.",
        "expiry_boundary": "The enforcing lookup reads prepared slots without decoding or checking TTL. "
        "Backend XDR admission and recording-mode snapshot hydration remain separate.",
    }
    if allocation:
        report["key_allocation"] = allocation
        report["map_lookup"] = map_lookup
        report["storage_admission"] = admission
        report["storage_ttl"] = ttl
        report["storage_lazy_entry"] = lazy_entry
        report["storage_clone"] = storage_clone
        report["snapshot_clone"] = snapshot_clone
        report["resource_inputs"] = resource_inputs
        report["host_setup"] = host_setup
        report["vm_arguments"] = vm_arguments
        report["lazy_entry_boundary"] = (
            "The decoded-entry model meters deserialization and LedgerEntry allocation. "
            "The XDR decoder and native key reconstruction and comparison are supplied callbacks. "
            "Borrow lifecycles and diagnostic decoration are outside the model."
        )
        report["lean_namespace"] = scope
        report["scoped_lean_sources_sha256"] = scoped_sources
    evidence = output / "native-storage-has.json"
    evidence.write_text(json.dumps(report, indent=2) + "\n")
    print(evidence)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--protocol", type=int, choices=(28, 30), default=30)
    for name in ("host", "output", "charon", "aeneas", "aeneas-library"):
        parser.add_argument(f"--{name}", type=Path, required=True)
    try:
        check(parser.parse_args())
    except (OSError, ValueError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"native storage presence audit failed: {error}\n")


if __name__ == "__main__":
    main()
