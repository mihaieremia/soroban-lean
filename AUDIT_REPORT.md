> **Historical snapshot at `ac10bd3`.** Counts and local paths below describe the December 7 refactor. See [compatibility checks](baseline/README.md) for reproducible measurements and [the verification plan](docs/VERIFICATION_PLAN.md) for current scope.

# SorobanLean Semantic Fidelity Audit & Refactoring Report (Classes 1–7 Complete)

**Repository:** `/home/truststaking/GitHub/soroban-lean` (branch `refactor/clean-soroban-lean`)  
**Lean Toolchain:** `leanprover/lean4:v4.36.0-rc2` (`lean-toolchain`)  
**Primary Soroban Target:** Protocol 30 (`soroban-env-host 30.0.0`, `soroban-env-common 30.0.0`, `stellar-xdr 30.0.0`, `stellar-strkey 1.0.1`, `soroban-sdk 28.0.0` / `29.0.1` / `30.0.0-rc.1`)  
**Reference Consumer (Read-Only):** `/home/truststaking/GitHub/rs-lending-xlm` (`soroban-sdk =28.0.0` / `soroban-env-host 28.0.2`, unmodified)

---

## 1. Executive Summary

We audited `SorobanLean` (`SorobanLean/Host/*`, `SorobanLean/SDK/*`, `examples/*`) and `aeneas-bridge/` (`SorobanLeanAeneas/*`, `soroban-sdk-aeneas-shim`, `soroban-host-trait`, `scripts/*`) across all seven security and bridge classes against the pinned Rust Soroban crate sources. All confirmed semantic divergences in Classes 1–7 have been fixed with formal regression theorems and automated checks (`13,353` LOC in `SorobanLean` across `58` files, down from `17,342` pre-task baseline LOC across `100` files; `540` LOC across `6` examples; `1,295` LOC across `6` files in `SorobanLeanAeneas` covering the full `SorobanHost` surface; `447` declarations audited with `#assert_standard_axioms`; zero `sorry`, zero custom axioms, zero Wasm/Guest/fuel/protocol leakage, and `/home/truststaking/GitHub/rs-lending-xlm` untouched).

---

## 2. Audit Coverage & Referenced Rust Ground Truth

| Security Class / Subsystem | Audited Lean Modules | Referenced Rust Sources |
| :--- | :--- | :--- |
| **Class 1: Authorization & Access Control** | `Auth`, `InvokerAuth`, `SourceAccountAuth`, `DelegatedAccountAuth`, `ClassicAccountAuth`, `AuthNonce`, `AuthPayload`, `CreationAuth`, `SignedAuthorization`, `LedgerState`, `SDK/Address` | `soroban-env-host-30.0.0/src/auth.rs`, `builtin_contracts/{invoker_contract_auth,account_contract,common_types}.rs`, `host_object.rs`; `soroban-sdk-30.0.0-rc.1/src/auth.rs` |
| **Class 2: Token/SAC Accounting & Math Conservation** | `Host/Math`, `SacContractBalance`, `SacAllowance`, `SacClassic`, `SacMetadata`, `StellarAsset`, `SDK/Int256`, `SDK/Math` | `soroban-env-host-30.0.0/src/builtin_contracts/stellar_asset_contract/{contract,balance,allowance,asset_info,metadata,event,storage_types}.rs`, `num.rs`; `soroban-sdk-28.0.0` & `30.0.0-rc.1` `token.rs` |
| **Class 3: Storage Isolation, TTL & Atomic Rollback** | `Storage`, `ContractTtl`, `ContractId`, `ContractCreation`, `AddressExecutable`, `LedgerContext`, `LedgerState`, `Transaction`, `SDK/Storage`, `SDK/Ledger`, `Value`, `RuntimeVal`, `ValueOrder`, `ScalarCodec`, `SymbolCodec`, `XdrReader`, `Bytes`, `VectorModel`, `MapModel`, `SDK/{Bytes,Vector,Map}` | `soroban-env-host-30.0.0/src/storage.rs`, `host/{frame,lifecycle,comparison,data_helper}.rs`, `host_object.rs`; `soroban-env-common-30.0.0/src/`; `stellar-xdr-30.0.0/src/generated/` |
| **Class 4: Cross-Contract Calls & Adversarial Reentrancy** | `LedgerState`, `Host/Error`, `SourceAccountAuth`, `SignedAuthorization`, `InvokerAuth` | `soroban-env-host-30.0.0/src/host.rs:2515-2578`, `host/frame.rs:233-289,1150-1182`, `host/error.rs:148-167`, `auth.rs:1667-1715` |
| **Class 5: Event Emission Integrity** | `Host/Events`, `SDK/Events`, `LedgerState` | `soroban-env-host-30.0.0/src/events/{mod.rs:244-258, internal.rs:161-205, system_events.rs}`; `soroban-sdk-30.0.0-rc.1/src/events.rs` |
| **Class 6: Core Cryptography** | `Endian`, `Int256Codec`, `ScValEncode`, `Sha256`, `Sha512`, `Keccak256`, `Shake`, `Ed25519`, `Ecdsa`, `ScalarField`, `StrKey`, `MuxedStrKey`, `SDK/Crypto` | `soroban-env-host-30.0.0/src/crypto/{mod,metered_scalar,bls12_381,bn254}.rs`; `stellar-strkey-1.0.1/src/{version,typ,crc,strkey}.rs`; `soroban-sdk-30.0.0-rc.1/src/crypto.rs` |
| **Class 7: `aeneas-bridge/` (Shim, Host Bridge & CI Hygiene)** | `SorobanLeanAeneas/{Types,HostBridge,CoreModels,Discriminant,Audit}.lean`, `soroban-sdk-aeneas-shim`, `soroban-host-trait`, `aeneas-bridge/scripts/test_check_standins.py`, `scripts/test_public.py`, `.github/workflows/public-checks.yml` | `soroban-sdk-28.0.0/src/token.rs:154`; `soroban-sdk-30.0.0-rc.1/src/{token.rs,muxed_address.rs,num.rs,storage.rs,error.rs}`; `soroban-sdk-macros-30.0.0-rc.1/src/syn_ext.rs:234-248` |

---

## 3. Confirmed Semantic Bugs Found & Fixed (M1–M6)

### Class 1: Authorization & Access Control

1. **BUG-1.1 — `CreationAuth` Frame Falsely Skipped Invoker Trackers During Indirect `CreateContract` Self-Authorization**
   - **Root Cause:** `SourceAccountAuth.authorizeContract` and `SignedAuthorization.tryInvoker` passed `current.contract` unconditionally to `InvokerAuth.consumeFirst`, which rejects `tracker.grantor == current`. On a `CreateContractHostFn` frame (`isContractCall = false`), `current.contract` is the deployer contract `A`, blocking `A -> B -> CreateContract(deployer = A)` indirect self-authorization (`soroban-env-host-30.0.0/src/auth.rs:1182-1215`).
   - **Fix & Regression Proof:** Changed `InvokerAuth.Tracker.tryMatch` and `InvokerAuth.consumeFirst` to accept `current : Option Auth.ContractId`, passing `current.contractFrame?` (`none` when `isContractCall = false`). Verified by `InvokerAuth.Tracker.none_current_can_match`, `InvokerAuth.Tracker.self_grant_cannot_match`, `SourceAccountAuth.authorizeContract_indirect_create_self_auth`, `SourceAccountAuth.authorizeContract_direct_contract_skips_own_trackers`, and `CreationAuth.indirect_deployer_authorized`.

2. **BUG-1.2 — `InvokerAuth.decodeEntry` Rejected `CreateContractHostFn` / `CreateContractWithCtorHostFn` With `.unsupportedValue`**
   - **Root Cause:** `InvokerAuth.decodeEntry` threw `.unsupportedValue` on creation auth entries instead of decoding `executable`, 32-byte `salt`, and `constructor_args` (`invoker_contract_auth.rs:77-130`).
   - **Fix & Regression Proof:** Implemented `InvokerAuth.decodeWithInvoker` (preserving `InvokerAuth.decode`) decoding both `CreateContractHostFn` and `CreateContractWithCtorHostFn`, rejecting `StellarAsset` executable with `.hostError 9 2` (`(Auth, InvalidInput)`). Verified by `InvokerAuth.decodeWithInvoker_create_contract`, `decodeWithInvoker_create_contract_with_ctor`, `decodeWithInvoker_rejects_stellar_asset`.

3. **Additional M1 Auth Fidelity Fixes:**
   - **`readBytes32` Error Code (`InvokerAuth.lean:113,129`):** Aligned non-32-byte salt rejection to `(Value, UnexpectedSize)` = `.hostError 8 9` (verified by `InvokerAuth.decodeWithInvoker_rejects_bad_salt_size`).
   - **`ClassicAccountAuth.authenticationError` (`ClassicAccountAuth.lean:8-12`):** Corrected to `.contractError 5` (matching `account_contract.rs` contract error recovery behavior; `authenticationError_recovery_equiv`).
   - **`SignedAuthorization.matchingInvocation` (`SignedAuthorization.lean:58-65`):** Enforced `SymbolCodec.validateObject` on function symbols before matching (`ofGrants_account_contract_fn_rejects_invalid_symbol`).

4. **BUG-1.3 — Split-Brain Auth Dispatch Bypassing `SignedAuthorization` & Temporary Nonce Storage**
   - **Root Cause:** `SDK.Address.require_auth*`, `StellarAsset.authorize`, and `CreationAuth` read only `state.auth` (`SourceAccountAuth`), bypassing `state.signedAuthorization`, while `SignedAuthorization.State.nonces` lived outside `state.store`.
   - **Fix & Regression Proof:** Implemented unified `LedgerState.authorizeAddress` and `LedgerState.authorizeAddressOpt` (`SorobanLean/Host/LedgerState.lean`) routing through `SignedAuthorization` when `some` and `SourceAccountAuth` when `none`, synchronizing `AuthNonce` writes with `Storage.Slot` (`nonceSlot`, `.temporary`, `LedgerKeyNonce` key) under footprint enforcement. Wired `SDK.Address.require_auth*` (`SDK/Address.lean`), `CreationAuth.authorizeWith` / `LedgerState.authorizeCreation` (`CreationAuth.lean`, `LedgerState.lean`), and `StellarAsset.authorize` (`StellarAsset.lean`). Reconciled legacy source-only theorems (`SDK.Address.require_auth_wrong_source`, `ConsumedFrame`, `StellarAsset.authorize_preserves_store`, `StellarAsset.transfer_preserves_other_slots`, `VaultProof.deposit_unauthorized_rollback`) with `signedAuthorization = none` alongside unified persistent-slot theorems (`StellarAsset.transfer_preserves_persistent_other_slots`, `SDK.Address.require_auth_preserves_non_nonce_slots`). Verified by `LedgerState.authorizeAddress_signed_consumes_nonce`, `authorizeAddress_signed_replay_rejected`, `authorizeAddress_signed_store_replay_rejected`, `authorizeAddress_signed_consumed_then_replay_rejected`, `authorizeAddress_source_explicit_args_enforced`, `SDK.Address.require_auth_for_args_single_grant`, `LedgerState.authorizeAddress_signed_explicit_args_enforced`, and `authorizeAddress_failed_rolls_back_nonce_and_store`.

5. **BUG-1.4 — `DelegatedAccountAuth.Tracker.ofSigners` Accepted Muxed Signers & Collapsed Ordering Errors**
   - **Root Cause:** `validAddress` accepted muxed addresses until `Tracker.enter`, and `validSigners` collapsed sibling-ordering checks and address checks into one `Bool` (`auth.rs:2108-2146`, `host_object.rs:269-284`).
   - **Fix & Regression Proof:** Added `DelegatedAccountAuth.Error.objectInvalidInput` (`.hostError 4 2`), checked strictly increasing sibling order first (`.authInvalidInput` `9 2`) before descending into nodes rejecting `.muxedAccount`/`.muxedContract` with `.objectInvalidInput` (`4 2`), and cleaned up `AuthNonce.invalidExpiration` naming misuse in `SignedAuthorization.lean`. Verified by `DelegatedAccountAuth.ofSigners_unsorted_siblings`, `ofSigners_muxed_account`, `ofSigners_muxed_contract`, and `objectInvalidInput_hostError`.

### Class 2: Token/SAC Accounting & Math Conservation

6. **BUG-2.1 — Direct `StellarAsset.balance` / `authorized` Skipped Instance/Code TTL Extension**
   - **Root Cause:** `StellarAsset.invoke` extended instance/code TTLs before `balance` and `authorized`, whereas direct `StellarAsset.balance` / `authorized` omitted `extend` (`stellar_asset_contract/contract.rs:200`).
   - **Fix & Regression Proof:** Split pure `rawBalance`/`rawAuthorized` from entry-point `balance`/`authorized` (both calling `extend ctx state` and returning updated `LedgerState.State`). Verified by `StellarAsset.balance_extends_ttl`, `authorized_extends_ttl`, `balance_invoke_same_ttl`, `authorized_invoke_same_ttl`, and self-transfer conservation `transfer_self_preserves_balance`.
   - **Deduplication (`SacContractBalance.lean`, `SacAllowance.lean`, `StellarAsset.lean`):** Eliminated the ~510-LOC `*_result` proof duplication and consolidated shared SAC field-decode/`Fits`/footprint helpers into `SacContractBalance.lean`.

7. **Additional M3 SAC Fidelity Fix (`SacMetadata.lean`):**
   - Consolidated strict XDR-compatible `SacMetadata.decodeAsset` and `decodeText` checks (discriminant ordering, map length, 32-byte issuer `(8, 9)`, code size `(8, 9)`, empty vector `(4, 1)`); verified by `decode_encode_text`, `decode_encode_asset`, `decode_asset_*`.

8. **BUG-2.2 — Missing Checked-Operation Elimination Lemmas in `Host.Math` & `SDK.Int256`/`SDK.Math` Split**
   - **Root Cause:** `Host.Math` only provided `.map BitVec.toNat` / `.map BitVec.toInt` specs, forcing downstream proofs (`QuoteProof.lean`) to maintain 28 lines of private shims.
   - **Fix & Regression Proof:** Added `u256_{add,sub,mul,div,rem,pow}_eq_ok(_iff)` and `i256_{add,sub,mul,div,rem,pow}_eq_ok(_iff)` plus overflow/div-zero lemmas in `SorobanLean/Host/Math.lean`, aligned `SDK/Int256.lean` & `SDK/Math.lean`, and simplified `examples/vault-quote/QuoteProof.lean` (removing private `observed`/`widen`/`*_exact` shims). Verified by `Host.Math.unit_u256_eq_ok`, `unit_i256_eq_ok`, and `VaultQuote.hostQuote_eq_formula`.

### Class 3: Storage Isolation, TTL & Atomic Rollback

9. **BUG-3.1 — Split Storage/TTL State & Uncoupled `LedgerState.Context`**
   - **Root Cause:** `LedgerState.Context` stored `time`, `ttlContext`, `classic`, `signedAuthorization`, and `ledgerInfo` independently, and `ContractTtl`/`ContractCreation.stage` were not exposed through coherent `LedgerState` operations (`storage.rs`, `frame.rs:238-270`).
   - **Fix & Regression Proof:** Added `LedgerState.Context.ofLedgerInfo` and `Context.Consistent` (`Context.ofLedgerInfo_consistent`), plus unified `LedgerState.{putContractData,delContractData,extendInstanceTtl,extendInstanceTtlV2,stageContractCreation}` synchronizing `store` and `contractTtl` via `projectStorage` / `projectReferences` / `effectiveReferences`. Verified by `Context.ofLedgerInfo_consistent`, `stageContractCreation_preserves_other_instances`, and `failed_creation_after_write_restores_both`.
   - **Additional M4 Validation (`ContractTtl.lean:424-500`):** Added `putContractDataVal` / `delContractDataVal` enforcing `ExecutableTag` persistent-only writes, 32-byte Wasm hash pointing to existing code, and forbidding deletion (`executable_tag_put_*`, `executable_tag_del_rejected`).

10. **BUG-3.2 — Legacy Toy Example vs Canonical `LedgerState` + `StellarAsset`**
    - **Root Cause:** `examples/cross-contract-transfer/Proof.lean` used a custom `Balances` map on `Transaction.step` rather than `LedgerState` + `StellarAsset` + `SDK.Storage`.
    - **Fix & Regression Proof:** Kept `SorobanLean/Host/Transaction.lean` as the pure generic atomic combinator and upgraded `examples/cross-contract-transfer/Proof.lean` to `LedgerState.runAtomic` + `StellarAsset.transfer` + `SDK.Address.require_auth` + `SDK.Storage` (`deposit_commits_and_preserves_other_slots`, `unauthorized_rolls_back`, `cap_failure_rolls_back_token_success`).

### Class 4: Cross-Contract Calls & Adversarial Reentrancy

11. **BUG-4.1 — Missing `LedgerState` Cross-Contract `call` / `tryCall`, Reentrancy Guard, and Failed-Child Rollback**
    - **Root Cause:** `Error.recoveryCode` and `afterFailedChild` existed in isolation without a `LedgerState` cross-contract call transition (`frame.rs:233-289,1150-1182`, `host.rs:2515-2578`).
    - **Fix & Regression Proof:** Preserved `HostError.recoveryCode` exact per `error.rs:148-167` (`recoveryCode_{contractError,reentry_prohibited,storage_exceededLimit,budget_exceededLimit,internalError}`), and implemented `LedgerState.ReentryMode` (`.prohibited`, `.selfAllowed`), `reentryDistance` (filtering active frames by `isContractCall`, skipping `CreateContractHostFn`), `LedgerState.call`, `LedgerState.tryCall`, and `LedgerState.runTx` over `ExceptT HostError (StateM State)`. On child error, `rollbackChild` restores `store`, `contractTtl`, `classic`, `delegatedAuth`, expires child-scoped invoker grants (`afterFailedChild`), and marks child events `inSuccessfulCall := false` via `Events.Buffer.rollback`. Verified by `LedgerState.reentry_A_B_A_prohibited_rollback`, `selfAllowed_immediate_ignores_create_contract_frame`, `tryCall_recovers_and_rolls_back`, and `tryCall_nonrecoverable_propagates`.

### Class 5: Event Emission Integrity

12. **BUG-5.1 — Missing `inSuccessfulCall` Flag & Event Buffer Rollback (`FromFailedCall`)**
    - **Root Cause:** `Events.ContractEvent` lacked `inSuccessfulCall` and `Buffer.rollback`, so failed child calls could not mark events `FromFailedCall` while preserving diagnostic/failed-call history (`events/internal.rs:161-205`, `events/mod.rs:244-258`).
    - **Fix & Regression Proof:** Added `inSuccessfulCall : Bool := true` to `Events.ContractEvent`, `Events.Buffer.rollback (mark : Nat)`, and `Events.Buffer.contractEvents` (filtering `ev.inSuccessfulCall && !ev.isSystem`), updating `SDK/Events.lean` and `examples/stateful-vault/VaultProof.lean`. Verified by `Events.Buffer.rollback_append`, `rollback_zero`, `contractEvents_rollback_zero`, and `contractEvents_rollback_append`.

### Class 6: Core Cryptography

13. **BUG-6.1 — Ed25519 Decompression / Strict Verification Alignment & `SDK.Crypto` Scalar Field Wrappers**
    - **Root Cause:** `Ed25519.decodePoint` / `decodeKey` must match `curve25519-dalek` 4.1.3 (`CompressedEdwardsY::decompress`, ZIP-215 rules per `ed25519_edge_cases.rs:90, 296`), which accepts `1 + 2^255` (`y = 1, sign = 1`) as `identity` (`x = 0`), while `verifyStrict` rejects `identity` via `smallOrder = true`; `SDK.Crypto` omitted `BLS12-381 Fr` / `BN254 Fr` scalar field wrappers (`Host.ScalarField`).
    - **Fix & Regression Proof:** Aligned `Ed25519.decodePoint` with `CompressedEdwardsY::decompress` (`X.conditional_negate`, returning `some identity` on `1 + 2^255`) while keeping strict rejection in `verifyStrict` (`identity_smallOrder`), exposed `SDK.Crypto` scalar-field wrappers/specs cleanly, and factored shared BE/LE codecs (`Endian.lean`) and Merkle-Damgård padding (`Sha256.lean`, `Sha512.lean`). Verified by `Ed25519.decodePoint_accepts_neg_zero_one`, `decodePoint_accepts_pos_zero_one`, and `verifyStrict_rejects_neg_zero_key`.

### Class 7: `aeneas-bridge/` & CI Hygiene

14. **BUG-7.1 — `soroban-sdk-aeneas-shim` ABI & Signature Divergences**
    - **Root Cause:** `token::{Client,StellarAssetClient,ClientMut,StellarAssetClientMut}::transfer` took `&Address` instead of `impl Into<MuxedAddress>` (and `approve` needed `&u32` on `&Env` clients per `soroban-sdk-macros` `derive_client.rs`), `token::Client::try_transfer` returned `Result<Result<(), Error>, Result<Error, Error>>` instead of `Result<Result<(), ConversionError>, Result<Error, InvokeError>>`, `token::StellarAssetClient` was a type alias lacking admin methods (`mint`, `set_authorized`, `clawback`, `set_admin`, `admin`, `authorized`, `trust`), and `U256`/`I256`/`Timepoint`/`Duration`/`storage().max_ttl()`/`Env::try_invoke_contract`/`SorobanHost::u256_*` methods were incomplete.
    - **Fix & Regression Check:** Added `MuxedAddress` (`From<&Address>`, `From<Address>`), `ConversionError`, `InvokeError` (`From<Error>`), `Timepoint`, `Duration`, full `U256`/`I256` checked/widening/byte methods, `storage::Storage::max_ttl()`, `extend_ttl_with_limits`, distinct `token::StellarAssetClient` & `StellarAssetClientMut`, `impl Into<MuxedAddress>` on `token::{Client,StellarAssetClient,ClientMut,StellarAssetClientMut}::{transfer,try_transfer}` and `&u32` on `approve` (per `soroban-sdk-macros` `derive_client.rs`), and `SorobanHost::{u256_*, try_token_transfer, try_invoke_contract}` while preserving **both** `&Env` (`&self`) and `&mut Env` (`*_mut`, `ClientMut`, `Env::*(&mut self, ...)`) extraction surfaces. Verified by `cargo check --manifest-path aeneas-bridge/rust/Cargo.toml` (zero warnings, zero tracked `Cargo.lock`).

15. **BUG-7.2 — `HostBridge.lean` & `Types.lean` Incomplete Coverage, M5 Alignment & Silent Error Collapse**
    - **Root Cause:** `HostBridge.liftHost` collapsed all `HostError` variants into `.fail .panic`, `HostBridge` omitted `U256`, `requireAuthForArgs`, `storageHas`, `extendTtl`, `extendInstanceTtl`, `ledgerSequence`, `ledgerTimestamp`, `currentContractAddress`, `tokenBalance`, `tokenAllowance`, `tokenTransferFrom`, `tokenMint`, `tokenBurn`, and `invokeContract`/`tryInvokeContract`, `Types.lean` lacked embedding/invariant theorems to `Host.Math.Word`/`SDK.Int256`/`SDK.Vector`/`Host.MapModel`, and M5's 5-field `Events.ContractEvent` + unified `LedgerState.authorizeAddress` broke `HostBridge.lean`.
    - **Fix & Regression Proof:** Added `HostOutcome` and `liftHostRecoverable` preserving `ContractError` / `InvokeError` codes while keeping non-recoverable host traps (`InternalError`, `Storage/Budget` `ExceededLimit`) as `.fail .panic`. Bridged `U256` (including `U256.host_half_up_total`), `requireAuth` & `requireAuthForArgs` (routed through `LedgerState.authorizeAddress` with `LedgerState.authorizeAddress_preserves_events`, `requireAuth_preserves_non_nonce_slots_and_events`, and scoped `requireAuth_preserves_store_and_events`), `storageHas` (`storageHas_after_set`, `storageHas_after_remove`), `extendTtl` (`extendTtl_preserves_values`), `extendInstanceTtl` (`extendInstanceTtl_preserves_auth_and_events`), `emitEvent` (5-field `ContractEvent`), `ledgerSequence`/`ledgerTimestamp`/`currentContractAddress`, `tokenBalance` (documenting its BUG-2.1 instance/code TTL footprint precondition via `tokenBalance_extends_ttl` & `tokenBalance_matches_invoke`), `tokenAllowance` (`tokenAllowance_preserves_store`), `sacTransferMuxed`/`trySacTransfer` (`trySacTransfer_contractError_preserves_state`), `tokenTransferFrom`/`tokenMint`/`tokenBurn`, and `invokeContract`/`tryInvokeContract` (`invokeContract_reentry_prohibited_fails`, `tryInvokeContract_recovers_contractError`, `tryInvokeContract_nonRecoverable_panics`). Connected `Types.lean` (`I256`, `U256`, `Vec`, `Map`, `MuxedAddress`, `InvokeError`) to `Host.Math.Word`, `SDK.Int256`, `SDK.Vector`, and `Host.MapModel`. Verified by `cd aeneas-bridge && lake build` (`447` declarations audited by `#assert_standard_axioms SorobanLeanAeneas`, zero `sorry`, zero custom axioms).

16. **BUG-7.3 — Build, Lockfile, and CI Hygiene Gaps**
    - **Root Cause:** `scripts/test_public.py` scanned untracked `Cargo.lock` files on disk, `.github/workflows/public-checks.yml` omitted `aeneas-bridge` and set `use-mathlib-cache: "false"`, and `check_standins.py` had no self-contained unit/fixture test independent of external crates.
    - **Fix & Regression Check:** Updated `scripts/test_public.py` to check only git-tracked `Cargo.lock` files via `git ls-files`, updated `.github/workflows/public-checks.yml` with `use-mathlib-cache: "true"` + Rust/stand-in/Lean bridge jobs, confirmed `aeneas-bridge/lakefile.toml` pins `aeneas` `rev = "0d21a9ec7bbbb110110cacc14464a47fd71c8705"`, and added self-contained `aeneas-bridge/scripts/test_check_standins.py` covering `verbatim`, `subset`, and `pinned` pass and drift-detection failure modes.

---

## 4. Protocol Version Differences (`28.0.2` → `29.0.1` → `30.0.0`)

Audited consumer pin (`rs-lending-xlm`: `soroban-sdk =28.0.0`, `soroban-env-host 28.0.2`) against SDK `29.0.1` and Host/SDK `30.0.0`:
1. **`extend_contract_data_ttl` Addition (`storage.rs`):** `soroban-env-host 28.0.2` (`storage.rs:611`) uses `li.sequence_number.checked_add(extend_to)` (failing on `u32` overflow), whereas `soroban-env-host 30.0.0` (`storage.rs:613`) uses `li.sequence_number.saturating_add(extend_to)` (clamped to `max_live_until`). `SorobanLean.Host.Storage` models Protocol 30 clamping (`min (time.sequence.toNat + extendTo.toNat) time.maxLiveUntil.toNat` in `Nat` arithmetic).
2. **Muxed Contract StrKeys (`W...`, version byte `176 = 22 << 3`):** Added in `stellar-strkey 1.0.1` / `stellar-xdr 30.0.0` (`ScAddress::MuxedContract`) and modeled in `SorobanLean/Host/MuxedStrKey.lean` + `StellarAsset.recipient`.
3. **ML-DSA (`ml_dsa_44/65/87_verify`):** Introduced in `soroban-env-host 30.0.0/src/crypto/ml_dsa.rs` (absent in `28.0.2`); excluded from the Wasm-free v1 crypto surface (see §5).

---

## 5. Intentionally Out-of-Scope Behaviors, Assumptions & Module Notes

1. **WebAssembly VM & Guest Linear Memory:** Wasm bytecode parsing/validation, `wasmi` traps, `GuestMemory`, and object handle tables are excluded; contract proofs target Host/SDK transitions or Aeneas-extracted pure Rust models.
2. **Budget / CPU & Memory Metering:** `Budget::charge` and `ScErrorType::Budget` triggers are omitted (except `HostError.recoveryCode` treating `Budget.ExceededLimit` `7 5` as non-recoverable).
3. **Storage Recording Mode & Automatic Restoration:** `FootprintMode::Recording` and `Storage::handle_maybe_expired_entry` restoration are outside `Host.Storage` / `ContractTtl`; transitions assume enforcing mode after ledger restoration and footprint formation.
4. **Protocol 30 Crypto Extensions Not Modeled:** `ML-DSA` (`ml_dsa_44/65/87_verify`), `Poseidon`/`Poseidon2` permutations, `BLS12-381` / `BN254` curve group & pairing ops (`g1_*`, `pairing_check` — only scalar field `Fr` is modeled in `Host.ScalarField`), and host PRNG (`ChaCha20Rng`).
5. **Classic Stellar Core Side-Effects Outside SAC:** Transaction fee/sequence bumping, DEX/AMM ops, claimable balances, and sponsorship reserve chains beyond `SacClassic` (`Account`/`Trustline` balance, liabilities, authorization flags, and Ed25519 signer weights/thresholds).
6. **Account Contract `__check_auth` Dispatch:** `SignedAuthorization` and `LedgerState.authorizeAddress` model custom account contract `__check_auth` abstractly via the `AccountAuth` (`SignedAuthorization.Authenticate AuthEffects`) callback (`defaultAccountAuth` verifies classic accounts and rejects custom contracts unless a contract-specific `__check_auth` handler is supplied).
7. **Standalone `SorobanLean.Host.Shake` Module:** `SorobanLean/Host/Shake.lean` (`40` LOC) provides a reusable FIPS 202 `shake128`/`shake256` XOF stream helper on top of `Keccak256` (not wired to a top-level host function, retained as a clean standalone crypto building block).
8. **System Events & Diagnostic Logging:** `log_from_linear_memory` and `update_current_contract_wasm` host calls are not wired as `LedgerState` entry points (`ContractCreation.executableValue` models executable encoding).

---

## 6. Recommendations for Contract Audits & Consumers

- **Construct contexts via `LedgerState.Context.ofLedgerInfo`:** Ensures `time`, `ttlContext`, `classic`, `signedAuthorization`, and `ledgerInfo` share one consistent ledger sequence and `maxLiveUntil`.
- **Use `LedgerState.call` / `tryCall` for cross-contract compositions:** Verify child failure paths against `rollbackChild` and `Events.Buffer.contractEvents` so leaked child storage, stale invoker grants, or `FromFailedCall` events cannot bypass invariants.
- **For `rs-lending-xlm` / Aeneas consumers:** Migrate custom axiomatized `Env` / `I256` / `U256` / `token::Client` shims onto `SorobanLeanAeneas` (`HostBridge` + `Types`), discharging arithmetic, SAC conservation, cross-contract `try_call` recovery, and storage isolation against `SorobanLean` theorems with `#assert_standard_axioms`.

---

## 7. Final Verification Results

| Check | Outcome | Summary |
| :--- | :---: | :--- |
| `python3 scripts/test_public.py` | **Pass** | Root `lake build` (`118` jobs), all `6` examples (`cross-contract-transfer`, `vault-quote`, `host-arithmetic`, `map-abi`, `vector-abi`, `stateful-vault`), zero `sorry`/custom axioms/Wasm refs, zero tracked `Cargo.lock`. |
| `cargo check --manifest-path aeneas-bridge/rust/Cargo.toml` | **Pass** | Compiles `soroban-sdk-aeneas-shim` (`1,263` LOC), `soroban-host-trait` (`132` LOC), and `soroban-sdk-aeneas-macros` (`38` LOC) cleanly. |
| `python3 aeneas-bridge/scripts/test_check_standins.py` | **Pass** | Self-contained fixture tests for `verbatim`, `subset`, and `pinned` pass (`7 items checked, 0 mismatches`) and drift-detection fail modes (`4 items checked, 4 mismatches`). |
| `cd aeneas-bridge && lake build` | **Pass** | `3,720` jobs; `#assert_standard_axioms SorobanLeanAeneas`: `447 declarations audited; axioms used: [propext, Quot.sound, Classical.choice]`, zero `sorry`. |
| `/home/truststaking/GitHub/rs-lending-xlm` | **Untouched** | Strictly read-only reference consumer; no modified or untracked changes introduced. |
