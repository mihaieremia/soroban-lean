"""Read core Wasm function imports. This is an inventory, never validation or execution."""
from collections import Counter, defaultdict
import hashlib
from io import BytesIO
import json
from pathlib import Path

from .execution import require

VALUE_TYPES = {0x7f: "i32", 0x7e: "i64", 0x7d: "f32", 0x7c: "f64"}


# The catalog selects declarations, not proofs. Name additional assumptions at
# the decoded boundary separately from the gaps shared by every reference.
LIMITATIONS = {
    "unknown": "The module and export pair is absent from the protocol 30 catalog.",
    "unmapped": "The catalog has no Lean reference for this import.",
    "signature_mismatch": "The imported Wasm function type differs from the catalog ABI.",
    "guest_abi": "Guest marshalling, object identity and host admission are outside this alias.",
    "metering": "The alias does not establish sufficient resources or exact execution charges.",
    "diagnostics_disabled": "Only the consensus path with logging disabled is modeled.",
    "event_buffer": "The model appends a decoded event. Final visibility depends on transaction commit.",
    "authorization": "The authorization state, grants and current frame must match the invocation.",
    "dispatch": "The caller supplies a registry of handlers corresponding to the invoked contract bodies.",
    "ledger": "The caller supplies a consistent, restored ledger and execution context.",
    "rollback": "The enclosing frame must roll back tentative effects on error.",
    "wasm_validation": "The caller must supply validation of the uploaded bytes and derived metadata.",
    "symbol_keys": "Map entries use admitted, strictly ordered symbol keys.",
    "scval": "Only modeled ScVal variants are covered. Host XDR limits and error translation remain open.",
    "sampling_fuel": "The model bounds rejection sampling. Exhaustion is inconclusive.",
    "pairing": "Equivalence of the reduced Tate and optimized Ate identity tests remains open.",
    "permutation": "Only admitted field elements, valid shapes and a degree-five S-box are covered.",
}


def projections(name, model):
    """Return additional limits of partial operations, including supplied callbacks."""
    if name == "log_from_linear_memory":
        return ["diagnostics_disabled"]
    if name == "contract_event":
        return ["event_buffer"]
    if name in ("call", "try_call"):
        return ["dispatch"]
    if name in ("require_auth", "require_auth_for_args", "authorize_as_curr_contract",
                "get_delegated_signers_for_current_auth_check"):
        return ["authorization"]
    if name == "delegate_account_auth":
        return ["authorization", "dispatch", "rollback"]
    if name == "upload_wasm":
        return ["wasm_validation", "ledger", "rollback"]
    if model.startswith("SDK.LifecycleBindings."):
        return ["ledger", "rollback"] + (["dispatch"] if name.startswith("create_") else [])
    if model.startswith(("Host.Storage.", "Host.StorageFrame.", "Host.LedgerState.", "Host.LedgerContext.",
                         "SDK.LedgerBindings.extend")) or name == "get_address_executable":
        return ["ledger"]
    if model.startswith("Host.MemoryAbi."):
        return ["symbol_keys"] if name.startswith(("map_", "sparse_map_")) else []
    if model.startswith(("Host.ScValEncode.", "Host.ScValDecode.")):
        return ["scval"]
    if model.startswith("Host.FramePrng."):
        return (["sampling_fuel"] if name in (
            "prng_u64_in_inclusive_range", "prng_vec_shuffle") else [])
    if model.startswith("Host.MlDsa."):
        return ["sampling_fuel"]
    if name.endswith("_multi_pairing_check"):
        return ["pairing"]
    if model.startswith("Host.Poseidon."):
        return ["permutation"]
    return []


def coverage(rows):
    status = Counter(row["status"] for row in rows)
    return dict(imports=len(rows), model_references=status["model_reference"],
                signature_matches=sum(row["signature_status"] == "matched" for row in rows),
                signature_mismatches=status["signature_mismatch"], unknown=status["unknown"],
                unmapped=status["unmapped"], projections=sum(row["scope"] == "projection" for row in rows))


class Reader(BytesIO):
    def take(self, n):
        value = self.read(n)
        require(len(value) == n, "truncated Wasm")
        return value

    def uint(self):
        value = 0
        for shift in range(0, 35, 7):
            byte = self.take(1)[0]
            value |= (byte & 127) << shift
            if byte < 128:
                require(value < 2**32, "invalid Wasm u32")
                return value
        raise ValueError("invalid Wasm u32")

    def vector(self):
        return self.take(self.uint())


def imports(data):
    reader = Reader(data)
    require(reader.take(8) == b"\0asm\1\0\0\0", "expected core Wasm")
    types = []
    seen = set()
    while tag := reader.read(1):
        block = Reader(reader.vector())
        if tag not in (b"\1", b"\2"):
            continue
        require(tag not in seen, "duplicate Wasm section")
        seen.add(tag)
        for _ in range(block.uint()):
            if tag == b"\1":
                require(block.take(1) == b"\x60", "expected function type")
                params, result = block.vector(), block.vector()
                require(set(params + result) <= VALUE_TYPES.keys(), "unsupported Wasm value type")
                types.append((params, result))
            else:
                module, name = block.vector().decode(), block.vector().decode()
                require(block.take(1) == b"\0", "expected function import")
                idx = block.uint()
                require(idx < len(types), "missing Wasm type")
                yield module, name, types[idx]
        require(not block.read(1), "trailing Wasm section data")


def _binding_obligations(report, catalog_bytes):
    """Enumerate pending refinement work, without treating aliases as evidence.

    Each entry refers to its import occurrence by zero-based position. The
    subject digest identifies the ABI and selected model across runs, while
    the manifest digest additionally binds the artifact and import order.
    """
    def digest(value):
        return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":")).encode()).hexdigest()

    goals = {
        "guest_abi": "Relate admitted guest words, memory and object handles to decoded arguments and results.",
        "host_refinement": "Prove equal return values, state changes and ordered errors against a pinned Rust host.",
        "metering": "Prove identical charges, resource limits and exhaustion behavior.",
    }
    entries = []
    counts = Counter()
    for index, row in enumerate(report["imports"]):
        available = row["status"] == "model_reference"
        stages = list(row["limitations"])
        if available:
            stages.insert(1, "host_refinement")
        status = "open" if available else "blocked"
        entry = dict(import_index=index, subject_sha256=digest([report["protocol"], row]),
                     status=status, required=stages)
        if available:
            prefix = "CandidateHost." + row["name"]
            entry["aliases"] = dict(admit=prefix + "_admit", decoded=prefix, export=prefix + "_export")
        entries.append(entry)
        counts.update(stages)

    obligations = dict(format="srbl-host-binding-obligations-v1", protocol=report["protocol"],
                       catalog_sha256=hashlib.sha256(catalog_bytes).hexdigest(),
                       wasm_sha256=report.get("wasm_sha256"), entries=entries,
                       blocked=sum(e["status"] == "blocked" for e in entries),
                       open=sum(e["status"] == "open" for e in entries), proved=0,
                       required_counts=dict(sorted(counts.items())),
                       descriptions={k: goals[k] if k in goals else LIMITATIONS[k] for k in sorted(counts)})
    obligations["sha256"] = digest(obligations)
    return obligations


def report(wasm=None):
    catalog_bytes = Path(__file__).with_name("host30.json").read_bytes()
    catalog = json.loads(catalog_bytes)
    rows = []
    by_module = defaultdict(list)
    result = dict(protocol=30, catalog_size=len(catalog), imports=rows, correspondence="open")
    if wasm is None:
        entries = [(mod, export, None) for mod, export in (key.split(".") for key in catalog)]
    else:
        data = wasm.read_bytes()
        result["wasm_sha256"] = hashlib.sha256(data).hexdigest()
        entries = imports(data)
    for module, export, signature in entries:
        row = dict(module=module, export=export, status="unknown", scope="unavailable",
                   signature_status="unknown", limitations=["unknown"])
        if signature is not None:
            params, results = signature
            row["wasm_signature"] = dict(params=[VALUE_TYPES[t] for t in params],
                                         results=[VALUE_TYPES[t] for t in results])
        rows.append(row)
        by_module[module].append(row)
        key = f"{module}.{export}"
        if key not in catalog:
            continue
        name, args, returns, model = catalog[key]
        row.update(name=name, args=args, returns=returns,
                   signature_status="not_checked" if signature is None else "matched")
        if signature is not None and signature != (b"\x7e" * len(args), b"\x7e"):
            row.update(status="signature_mismatch", signature_status="mismatched",
                       limitations=["signature_mismatch"])
        elif model:
            extra = projections(name, model)
            row.update(status="model_reference", lean="SorobanLean." + model,
                       scope="projection" if extra else "decoded_operation",
                       limitations=["guest_abi", "metering", *extra])
        else:
            row.update(status="unmapped", limitations=["unmapped"])
    result["coverage"] = coverage(rows)
    result["model_references"] = result["coverage"]["model_references"]
    result["module_coverage"] = {key: coverage(group) for key, group in by_module.items()}
    used = {key for row in rows for key in row["limitations"]}
    result["limitation_details"] = {key: LIMITATIONS[key] for key in sorted(used)}
    result["binding_obligations"] = _binding_obligations(result, catalog_bytes)
    return result


def bindings(data):
    lines = ["import SorobanLean", "", "-- Decoded model aliases only. ABI correspondence is open.",
             "namespace CandidateHost"]
    names = {r["name"]: r["lean"] for r in data["imports"] if "lean" in r}
    for name, ref in sorted(names.items()):
        lines.append(f"abbrev {name} := @{ref}")
    for name, row in sorted({r["name"]: r for r in data["imports"] if "lean" in r}.items()):
        # The catalog supplies trusted type strings. The decoded implementation
        # and the typed guest boundary remain separate obligations.
        abi = "SorobanLean.Host.GuestAbi"
        lines.extend([f"def {name}_admit (f : {abi}.Frame) := {abi}.admitArgs f {json.dumps(row['args'])}",
                      f"def {name}_export (f : {abi}.Frame) := {abi}.exportResult f {json.dumps(row['returns'])}"])
    return "\n".join([*lines, "end CandidateHost", "#assert_module_standard_axioms", ""])
