# A checked announcement from a pinned storage module

The [storage example](../../../examples/storage-contract/contract/src/lib.rs) requires the author to authorize `announce_limit` and publishes the supplied u32 under the topic `LIMIT`. The [existing SDK test](../../../examples/storage-contract/contract/tests/wasm_endpoint.rs) checks the absence of an event on denial and the event for 10 with mocked authorization. The [Lean observation](Goal.lean) checks the optimized module for every canonical u32, every prior list of successful events for this contract and arbitrary application storage. Success returns void, checks the supplied author, restores the stack pointer, appends exactly one event and preserves storage. Denial or either capacity failure leaves the observed ledger unchanged.

## Offline replay

Use the trusted project checkout and [input pins](certificate.json). The supplied module must have SHA-256 `8327adef6b27c3c461d761aa9b97e8ebea1671a2ee97c5934d1f23d47082c183`. Rechecking requires Python 3, Lean 4.36.0-rc2 on x86_64 Linux and wasm-tools 1.263.0. No Lake or Cargo cache is required for this step.

```bash
python3 experiments/wasm/announce/recheck.py path/to/storage_contract.wasm --out /fresh/check
```

The [verifier](recheck.py) checks artifact and source hashes, stages only the section and memory helpers from the fee proof, validates Wasm and rebuilds the Lean modules. It checks three audit records and nine elaborated statement hashes. Keep `report.json` and `lean.log`. Exit 3 indicates incomplete evidence.

To reproduce the build and sample too, prime Rust 1.100.1, the wasm32v1-none target, Stellar CLI 30.0.1 and the Cargo crates from [fee.lock](../fee.lock). The two example crates have the same dependency list. The [driver](replay.sh) renames only the local package entry in a disposable copy of that lock, runs the optimizing build and rechecks the result. It also checks the SDK sample against the very same bytes and runs [input controls](test_recheck.py).

```bash
CARGO_BUILD_JOBS=5 bash experiments/wasm/announce/replay.sh /fresh/trial
```

The controls supply valid Wasm with a changed import or a reachable `i64.xor` in place of `i64.and`. Both fail the artifact check. Separately, Lean proves that changing any of the three reachable bindings prevents decoding, and the altered instruction yields no modeled result even when invoked directly. Missing resource entries and weakened statement types also fail the Python checks.

## Restricted semantics

The [machine](Machine.lean) checks the section layout, signatures, import indices, protocol 28 and export index 6. Other exported functions have no reachable calls from this entry. The only supported branch is the void if guarding the body before an unreachable instruction. The stack interpreter handles the exact immediates, including signed LEB constants, and executes the two tag comparisons in a segment with 16 fuel. The remaining segment has 48 fuel. Unsupported transitions and exhausted fuel yield no result. Two malformed input witnesses take the trap path.

The instance starts with 16 zero pages and stack pointer 1048576. A valid AddressObject is the sole relative object at index zero. Memory stores and loads use bounds-checked little-endian bytes. The event payload is masked by the actual Wasm instructions. The following imports use the restricted protocol 28 interpretation.

| Binding | Effect |
| --- | --- |
| `a.0` | Read the author from the stack frame via Wasm `i64.load`. Apply a supplied authorization decision for that author and invocation. Record the checked reference on success. |
| `v.g` | Read one immediate topic through a tagged address and count. Allocate the vector in relative slot one if available. |
| `x.1` | Resolve this vector and stage one event if there is capacity. Only a normal return appends it to the observed list. |

The success domain grants both slots and assumes sufficient host and instruction resources. These capacities are abstract model inputs. The model omits signatures, authorization trees, actual CPU and memory fees, diagnostic events, collectors and other transaction effects. The checked result is specific to the stated execution model. Production host fidelity, deployment identity, compiler correctness and independent review remain open. Trust includes the certificate and checker, byte staging, hashing, validation, the Lean toolchain and the interpretation of the Wasm and Soroban operations.
