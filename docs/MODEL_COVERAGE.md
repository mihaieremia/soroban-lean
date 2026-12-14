# Soroban model coverage

Matrix version 1 · Lean 4.36.0-rc2 · protocol 30 model target

The rows below identify checked statements a consumer can reuse. A Lean theorem establishes behavior of the named definition under its hypotheses. A reference comparison observes specific inputs. A Wasm test exercises a compiled example in a test host. None of these by itself establishes correspondence across protocol versions, deployed hosts or arbitrary compiled artifacts.

## Versions and reproducibility

| Layer | Version or evidence |
|---|---|
| Host model | The [historical audit](../AUDIT_REPORT.md) targeted soroban-env-host and soroban-env-common 30.0.0. This matrix carries forward that scope without claiming a fresh line-by-line upstream comparison. |
| XDR comparison | Stellar CLI 30.0.1 with stellar-xdr 30.0.0. The checker verifies both versions before encoding. |
| Bundled fee and storage Wasm tests | Both Cargo manifests pin soroban-sdk 28.0.0. This run resolved soroban-env-host 28.0.2 and stellar-xdr 28.0.0. Local Cargo lockfiles can change. |
| Extraction | See the [toolchain pins](../cli/compatibility.json) and [Rust bridge inventory](../baseline/rust.json). Opaque SDK calls require explicit interpretation. |
| OpenZeppelin | The library models Stellar Contracts 0.8.0. Proofs about modeled operations require additional correspondence work for consumers of a particular crate revision. |

Run these commands from the repository root with the pinned tools. The first pair needs Lean, Python and Stellar CLI. The contract checks also require the installed srbl wheel, Cargo and extraction tools.

```bash
lake build
python3 scripts/compat/reference.py
srbl verify --manifest examples/fee-split/srbl.json --require-coverage
srbl verify --manifest examples/storage-contract/srbl.json --require-coverage
```

The [reference fixture](../scripts/compat/reference.lean) checks three scoped theorems under the project's standard axiom policy. For all 32-bit words, `u32_layout` gives the tag and big-endian payload and `u32_payload` recovers the word at offset four with an arbitrary suffix. For a successful SDK model write with a codec that encodes the supplied value as a u32, `stored_u32_xdr` identifies the bytes of the value at the selected slot. These claims concern the ScVal, excluding the surrounding ledger entry and its metadata.

The executable part compares 19 distinct values against `stellar xdr encode --type ScVal` and compares the SHA-256 digest of each encoding against Python's hashlib. Inputs include signed and unsigned boundaries, time values, opaque and UTF-8 data, a symbol, a vector and a map. The checker fails on mismatched bytes, digests, versions or case count.

## Operation matrix

Module names below are relative to [SorobanLean](../SorobanLean/). The last column specifies the additional evidence available here or the remaining scope.

| Operation | Checked Lean anchor | Evidence and limits |
|---|---|---|
| Write, read, remove | [SDK.Storage](../SorobanLean/SDK/Storage.lean) · get_after_set, get_after_remove | Codec round-trip and access hypotheses. The storage contract compares selected reads around two writes. The reference fixture covers the modeled raw u32 value. |
| Instance persistence | [Host.StorageFrame](../SorobanLean/Host/StorageFrame.lean) · dirty_access, denied_rollback, commit | [Frame tests](../tests/host/StorageFrame.lean) cover late write denial and rollback. Requires decoded, restored entries. Internal self-reentry needs a separate flush. |
| Frame randomness | [Host.FramePrng](../SorobanLean/Host/FramePrng.lean) · reserve_position, unused | [Frame tests](../tests/host/FramePrng.lean) cover nested calls and reseeding with Rust vectors. Requires a supplied host seed and valid handles. Sampling can exhaust its fuel. |
| Archived entries | [RestoredFrame](../SorobanLean/Host/RestoredFrame.lean) · persistent_restored, restore_promotes, failed_preserves_ledger | [Tests](../tests/host/RestoredFrame.lean) exercise explicit snapshots, TTL, footprints and rollback. Archive contents are supplied. |
| Smart accounts | [AccountCallback](../SorobanLean/Host/AccountCallback.lean) · custom_success, requireAuth_failed | [Tests](../tests/host/AccountCallback.lean) cover nonce handling and atomic failure with a supplied callback registry. |
| Decoded vector operations | [VecRefinement](../SorobanLean/Host/VecRefinement.lean) · execute_refines | The Lean list and array models agree for 14 operations. The separate [Rust check](../experiments/vec-reference/README.md) compares 430 observations across 17 host methods on u32 vectors. |
| Atomic TTL updates | [Host.FrameTtl](../SorobanLean/Host/FrameTtl.lean) · commit, rollback, failed_extension | [Tests](../tests/host/FrameTtl.lean) cover shared executable references and a denied flush. Assumes decoded requests and restored entries. |
| Nested authorized calls | [Host.AuthorizedCall](../SorobanLean/Host/AuthorizedCall.lean) · direct_parent, invoke_denied | [Tests](../tests/host/AuthorizedCall.lean) cover commit and outer rollback. Requires a registry of handlers and the default classic authenticator. |
| Byte operations | [Host.Refinement](../SorobanLean/Host/Refinement.lean) · execute_refines, call_refines, call_success | [Tests](../tests/host/Refinement.lean) check typed guest calls. The reference semantics use Lean lists. General Rust and metering correspondence remain open. |
| Entry lifetime | [Host.Storage](../SorobanLean/Host/Storage.lean) · extend_contract_data_ttl_v2_preserves_value | Modeled ledger time and footprint. No live archival or restoration comparison. |
| Contract lifetime | [Host.ContractTtl](../SorobanLean/Host/ContractTtl.lean) · extend_code_wasm_preserves_instance | Modeled instance and code entries. The reference fixture does not run ledger maintenance. |
| Authorization | [Host.LedgerState](../SorobanLean/Host/LedgerState.lean) · authorizeAddress_signed_consumes_nonce, authorizeAddress_preserves_non_nonce_slots | The storage Wasm example exercises denial and mocked success. Real signature validation and account callbacks remain outside that sample. |
| Accounts and assets | [Host.StellarAsset](../SorobanLean/Host/StellarAsset.lean) · transfer_effect, allowance_effect, transfer_self_preserves_balance | State and authorization assumptions are explicit. The [transfer example](../examples/cross-contract-transfer/Proof.lean) checks a model. |
| Events | [Host.Events](../SorobanLean/Host/Events.lean) · record_order, Buffer.contractEvents_rollback_append | The [Wasm regression](../examples/storage-contract/contract/tests/wasm_endpoint.rs) checks one topic, value and contract ID. Event visibility depends on the modeled buffer projection. |
| Atomic commit and rollback | [Host.LedgerState](../SorobanLean/Host/LedgerState.lean) · runAtomic_ok, runAtomic_error | The storage proof wraps a stateful extracted core. Public Wasm calls sample behavior. Resource exhaustion and traps require separate semantics. |
| Map and vector | [SDK.Map](../SorobanLean/SDK/Map.lean) · try_get_after_set and [SDK.Vector](../SorobanLean/SDK/Vector.lean) · try_get_spec | A supplied comparator and decoder govern the model. One map and one vector have XDR byte comparisons. |
| ScVal and XDR | [Host.ScValEncode](../SorobanLean/Host/ScValEncode.lean) · encode_discriminant, encode_word_aligned | 19 byte comparisons. Validated inputs and ordered map entries are assumed. No full guest admission, size-limit or depth-limit proof. |
| Integer operations | [SDK.Math](../SorobanLean/SDK/Math.lean) · U256.checked_add_spec, I256.checked_div_spec | Range and arithmetic error behavior are checked in Lean. The extracted fee example separately covers a u32 operation. Wide integer XDR samples check representation only. |
| Cryptography | [SDK.Crypto](../SorobanLean/SDK/Crypto.lean) · sha256_bytes, ed25519_verify_spec, secp256r1_verify_spec | SHA-256 has 19 independent digest comparisons. Other wrappers and field operations are model-level claims. No general cryptographic correctness claim. |
| Curve points | [Host.PointCodec](../SorobanLean/Host/PointCodec.lean) · decode_encode, encode_decode | Round trips for successfully encoded or decoded uncompressed coordinates. Curve and subgroup membership require separate checks. |
| SDK curve operations | [AdvancedCrypto](../SorobanLean/SDK/AdvancedCrypto.lean) · Affine.checked_add_spec, Fr.mul_inv | Typed operations on decoded values. The pairing wrappers inherit the assumptions of the host model. |
| SDK environment | [SDK.Environment](../SorobanLean/SDK/Environment.lean) · u32_from_xdr, Frame.copy_into_slice_spec, Frame.gen_range_half_open | The caller provides guest memory and frame-local random state. Sampling has bounded fuel. |
| Deployment | [Host.ContractCreation](../SorobanLean/Host/ContractCreation.lean) · stage_effect, stage_load_instance | Modeled creation and instance lookup. Deployment transactions, code validation and deployed code identity need separate evidence. |
| Invocation | [SDK actions](../SorobanLean/SDK/Invocation.lean) and [host frames](../SorobanLean/Host/Invocation.lean) | Callee context, direct parent authorization under the unsigned model, persistent writes with codec and access hypotheses, nested success, recoverable failure and parent rollback. Dispatch and append-only event history are assumptions. |
| Extracted evaluator | [Cost](../experiments/budget-reference/Cost.lean) · charge_refines | [Replay](../experiments/budget-reference/README.md) checks the 30.0.1 evaluator against the Lean model for every input with explicit saturating multiplication and an unused error type. |
| Metering | [Budget](../SorobanLean/Host/Budget.lean) | Selected protocol 30 cost components, saturation, scale, CPU and memory failure order, refund and fuel. Full execution charge traces and network cost parameters remain external. |

The storage and fee examples exercise selected behaviors on SDK 28. Their results should stay separate from the protocol 30 model target. A consumer upgrading dependencies should review the operation-specific assumptions, regenerated definitions, external bindings, new model fingerprints and theorem types.

## Inspect host imports

`srbl host` targets the production interface in `soroban-env-common 30.0.0`.
The [generator](../scripts/compat/host.py) pins the input digest and excludes
the two test declarations. All 200 production imports have candidate Lean
references. Under the current catalog, 151 select decoded operations
and 49 carry additional projection limitations. The generated aliases and
400 typed argument and result helpers elaborate under the standard axiom
policy. The helpers check signature wrappers using
[GuestAbi](../SorobanLean/Host/GuestAbi.lean). Connecting each decoded
implementation to those wrappers and faithfully accounting for all calls
remains open.
A reference can cover just a decoded operation within a larger host call.
For example, the logging model assumes diagnostics are disabled. The
lifecycle bindings accept supplied validation and dispatch functions.
The [fee replay](../experiments/wasm/host30/README.md) separately checks
eight exact output encodings on the protocol 30 Rust host.

Run from the tool checkout with the installed wheel and a local contract.

```bash
work=$(mktemp -d)
srbl host --wasm "$WASM" --lean "$work/Bindings.lean" --json > "$work/imports.json"
jq '{coverage, module_coverage, limitation_details}' "$work/imports.json"
jq '.imports[] | {module, export, name, status, lean, scope, limitations, signature_status, wasm_signature}' "$work/imports.json"
lake env lean "$work/Bindings.lean"
```

Omit `--wasm` to generate all aliases. The reader expects core Wasm function
imports and simple numeric types. It compares guest i64 parameter counts
and result types. Unknown names, signature mismatches and unmapped imports
receive no aliases. The inventory includes imports regardless of reachability.
It cannot validate the module, infer the runtime protocol, decode every host
object, supply the application dispatch relation or prove equivalence.
`correspondence` stays open. Use the actual SDK and host versions in reports.

`coverage` counts import declarations. `module_coverage` gives the same
counts for each Wasm module key, including unknown modules. Two identical
imports count twice, even though the generated Lean file contains a single
alias for their name. `signature_matches` counts known imports whose observed
parameters and results match the expected Wasm types.
In catalog mode every `signature_status` is `not_checked` and the match
count is zero. When reading Wasm, `wasm_signature` records the observed
types, and `signature_status` is `matched`, `mismatched` or `unknown`.

| Import scope | How to use the row |
| --- | --- |
| `decoded_operation` | Check the Lean definition on decoded inputs. The guest ABI and metering still need separate evidence. |
| `projection` | Also inspect the additional assumptions or omitted behavior in `limitations`. These rows are included in both `projections` and `model_references`. |
| `unavailable` | Inspect `status` for an unknown name, mismatched signature or missing mapping. No alias is emitted. |

The top-level `limitation_details` explains each code used in the report.
For example, the pinned fee module imports `v.g`, or
`vec_new_from_linear_memory`. Its two i64 arguments and single i64 result
match the catalog. [MemoryAbi](../SorobanLean/Host/MemoryAbi.lean)
reads the words and translates handles using an explicit frame. Its
round-trip theorems assume valid memory, admitted objects and sufficient
resources. A trap can leave partial effects before enclosing VM rollback.

| Additional boundary | Model and remaining assumptions |
|---|---|
| Map and vector operations | [CollectionAbi](../SorobanLean/Host/CollectionAbi.lean) supplies value ordering and packed search results on admitted inputs. |
| Encoded curve points | [PointAbi](../SorobanLean/Host/PointAbi.lean) covers 20 operations. Pairing identity equivalence remains open. |
| Calls and rollback | [Dispatch](../SorobanLean/Host/Dispatch.lean) resolves ledger entries and restores state on failure. The handler registry must correspond to deployed code. |
| Extracted evaluator | [Cost](../experiments/budget-reference/Cost.lean) · charge_refines | [Replay](../experiments/budget-reference/README.md) checks the 30.0.1 evaluator against the Lean model for every input with explicit saturating multiplication and an unused error type. |
| Metering | [Meter](../SorobanLean/Host/Meter.lean) covers 95 default cost rows and 16 decoded operations. It assumes supplied traces and fuel. |
| Pure SDK collections | [Collection externals](../aeneas-bridge/COLLECTIONS.md) cover selected shim signatures and a separate Lean model. |
| Compiled arithmetic | [Checked arithmetic](../experiments/wasm/checked/README.md) connects two restricted exports to their extracted source under explicit calling conventions. |

To reproduce the index and check the focused models with local caches, run

```bash
python3 scripts/compat/host.py ~/.cargo/registry/src/*/soroban-env-common-30.0.0/env.json
lake build
work=$(mktemp -d)
srbl host --lean "$work/All.lean" --json > "$work/host.json"
jq -e '.model_references == 200 and .catalog_size == 200' "$work/host.json"
lake env lean "$work/All.lean"
lake env lean tests/host/Bindings.lean
lake env lean tests/host/Guest.lean
for module in GuestAbi MemoryAbi CollectionAbi Dispatch Meter PointAbi; do
  lake env lean "tests/host/$module.lean"
done
lake env lean tests/host/CurveGroup.lean
lake env lean tests/host/Invocation.lean
lake env lean tests/host/Budget.lean
lake env lean tests/host/LinearMemory.lean
```

## Compare selected host operations offline

The [byte comparison](../experiments/host-reference/README.md) checks
275 observations from twelve Rust host 30.0.1 operations, including typed
errors. Lean separately proves length, lookup, replacement and slicing
agree with list semantics on the admitted domains. The sample comparison
connects concrete Rust outputs to Lean. The list theorems quantify over
Lean inputs. Neither establishes equivalence of the complete Rust host.


The [guest tests](../tests/host/Guest.lean) exercise decoded values and
memory. Lean also proves the u32 ScVal round trip and dense and sparse map
field round trips following successful construction. The
[SDK tests](../tests/host/Bindings.lean) exercise address, ledger and
lifecycle operations. These projections omit parts of metering and error
priority when several arguments are malformed.

Run the comparisons after building the library, with the local Cargo
registry primed for the host, Wycheproof 0.7.0 and PRNG fixtures.

```bash
python3 tests/host/poseidon_vectors.py
python3 tests/host/mldsa_vectors.py --all --jobs 4
bash tests/host/prng.sh
bash tests/host/hash_to_curve.sh
bash tests/host/pairing.sh
```

| Comparison | Coverage |
| --- | --- |
| Poseidon and Poseidon2 | Four width-three vectors on BN254 and BLS12-381 |
| ML-DSA | 631 Wycheproof verification cases across three variants. The Lean sampler has bounded fuel. |
| PRNG | 192 observations including stream positions across eight seeds using Rust library primitives |
| Hash to curve | 18 points and five error outcomes on the pinned BLS12-381 host |
| Pairing | 15 cases on two curves. General equivalence of the Tate and optimized Ate identity tests remains open. |

## SDK Version & Bridge Coverage

This section inventories `cli/srbl_core/sdk_lines.json`, `aeneas-bridge/rust/soroban-sdk-aeneas-shim` (+ `soroban-sdk-aeneas-macros`), and `cli/srbl_core/llbc_effects.py` against the public APIs of `soroban-sdk` `20.5.0`, `22.0.7`, `26.1.1`, `28.0.0`, and `30.0.0`.

### 1. SDK lines (`cli/srbl_core/sdk_lines.json` & `sdk_versions.py`)

| Line | SDK | Host | Rustc (`wasm32v1-none`) | Semantics | Notes |
| --- | --- | --- | --- | --- | --- |
| `20` | `20.5.0` | `20.3.0` | `1.86.0` | `substituted` | Verified legacy line |
| `22` | `22.0.7` | `22.1.3` | `1.86.0` | `substituted` | Verified legacy line |
| `26` | `26.1.1` | `26.1.4` | `1.98.1` | `substituted` | Added for SDK 26 workspaces |
| `28` | `28.0.0` | `28.0.2` | `1.99.1` | `substituted` | Bundled fee/storage examples |
| `30` | `30.0.0` | `30.0.0`, `30.0.1` | `1.100` | `modeled` | Target Lean/host/shim line |

### 2. `aeneas-bridge` shims (`soroban-sdk-aeneas-shim` & `soroban-sdk-aeneas-macros`)

- **Covered across SDK 20–30**: `Env` (`storage`, `events`, `ledger`, `crypto`, `prng`, `logs`, `deployer`, `current_contract_address`, `invoke_contract`, `try_invoke_contract`, plus `*_mut` stateful variants), `Storage` (`instance`, `persistent`, `temporary`, `max_ttl`), `Instance`/`Persistent`/`Temporary` (`has`, `get`, `set`, `remove`, `update`, `try_update`, `extend_ttl`, `extend_ttl_with_limits` on `Instance`/`Persistent`), `Events` (`publish`, `publish_event`, `publish_vals`), `Address` (`from_str`, `from_string`, `from_string_bytes`, `to_string`, `require_auth`, `require_auth_for_args`, `executable`, `exists`), `MuxedAddress`, `Map`, `Vec`, `Bytes`/`BytesN`/`String`/`Symbol`, `I256`/`U256`/`Timepoint`/`Duration`, `Deployer`/`DeployerWithAddress`/`DeployerWithAsset` (including `*_with_limits` and `deploy`/`deploy_v2`/`deploy_contract`), `Prng`, `Logs`, `token::{Client, TokenClient, StellarAssetClient}` (SEP-41 + Stellar asset admin/mint/clawback/trust), `auth`, `xdr::ToXdr`, `unwrap::UnwrapOptimized`, and macros (`#[contract]`, `#[contractimpl]`, `#[contracttype]`, `#[contracterror]`, `#[contractevent]`, `#[contractclient]`, `#[contracttrait]`, `#[contractmeta]`).
- **Remaining unshimmed / out-of-scope APIs**:
  - `crypto::bls12_381::Bls12_381` (SDK 22+), `crypto::bn254::Bn254` (SDK 25/26+), `Crypto::{poseidon_permutation, poseidon2_permutation}` (SDK 25/26+), and `Crypto::{ml_dsa_44_verify, ml_dsa_65_verify, ml_dsa_87_verify}` (SDK 30): modeled in Lean (`SorobanLean/SDK/AdvancedCrypto.lean`, `SorobanLean/Host/PointAbi.lean`), not yet exposed in the Rust Aeneas shim.
  - `Address::{from_payload, to_payload, env, as_object, to_object, as_val, to_val}` and `Vec::{shuffle, to_shuffled, to_vals}`.
  - `Env::{custom_account, executable_refs, upload, upload_at, cost_estimate, budget, as_contract, try_as_contract}` and test-only `Env` helpers (`mock_all_auths`, `register*`, `from_snapshot*`).
  - `soroban-sdk-macros` items `contractargs`, `contractfile`, `contractimport`, `contractspecfn`.

### 3. LLBC SDK table (`cli/srbl_core/llbc_effects.py`)

- **Recognized**:
  - `Env`: `storage`, `events`, `ledger`, `crypto`, `logs`, `deployer`, `prng`, `current_contract_address`, `invoke_contract`, `try_invoke_contract`, `panic_with_error`.
  - `Storage` & durability buckets (`Persistent`, `Temporary`, `Instance`): `get`, `has`, `set`, `remove`, `update`, `try_update`, `extend_ttl`, `extend_ttl_with_limits` (SDK 26+), `bump`, `Storage::max_ttl`.
  - `Events`: `publish`, `publish_event` (SDK 23+/26+), `soroban_sdk::events::Event::publish` (`#[contractevent]` trait).
  - `Address`: `require_auth`, `require_auth_for_args`.
  - `TokenClient` / `Client` / `StellarAssetClient`: `new`, `transfer`, `transfer_from`, `approve`, `balance`, `allowance`, `spendable_balance`, `burn`, `burn_from`, `mint`, `decimals`, `name`, `symbol`, `admin`, `set_admin`, `authorized`, `set_authorized`, `clawback`, `trust`, plus `try_*` variants.
  - `Deployer` / `DeployerWithAddress` / `DeployerWithAsset`: `with_current_contract`, `with_address`, `with_stellar_asset`, `update_current_contract`, `update_current_contract_wasm`, `deploy`, `deploy_v2`, `deploy_contract`.
  - `Map`: `new`, `get`, `get_unchecked`, `try_get`, `try_get_unchecked`, `contains_key`, `set`, `remove`, `remove_unchecked`, `len`, `is_empty`, `keys`, `values`.
  - Closures (`FnOnce::call_once`, `FnMut::call_mut`, `Fn::call`), identity conversions (`clone`, `into_val`, `from_val`, `into`, `from`, `to_owned`, `borrow`, `deref`), `Option`/`Result` unwraps, and panics.
- **Fail-closed boundary**: Any unrecognized call under `_EFFECTFUL` (`soroban_sdk::storage::`, `soroban_sdk::events::`, `soroban_sdk::token::`, `soroban_sdk::deploy::`, `soroban_sdk::prng::`, `soroban_sdk::env::internal::`, `soroban_env_host::`, `soroban_env_common::env::`, etc.) emits an `opaque` effect with `may_write=True` rather than silently dropping effects.

