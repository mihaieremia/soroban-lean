# soroban-lean

Turn-key Lean 4 formal verification foundation for Stellar Soroban and OpenZeppelin Stellar smart contracts.

`soroban-lean` provides a pure, value-level Lean 4 specification of Soroban host and SDK semantics—covering authorization, composable `#[contracttype]` storage codecs & TTL isolation, Stellar Asset Contract (SAC) token conservation, atomic transaction rollback, cross-contract composition, event emission, and core cryptography—together with:

- **Pre-verified OpenZeppelin Stellar (`0.8.0`) models** (`SorobanLean.OpenZeppelin.*`) for `Ownable`, `RoleTransfer`, `AccessControl`, `Pausable`, `Upgradeable`, `Timelock`, scale-agnostic fixed-point `Math` (`i128_fixed_point` / `i256_fixed_point`), SEP-41 `FungibleToken`, `NonFungibleToken` (such as position NFTs), and SEP-41 / ERC-4626 `FungibleVault` (`Vault` & `CappedVault`).
- **Zero-boilerplate Aeneas Lean 4.28 bridge (`aeneas-bridge/`)**: `module`-ready `SdkModels` and scale-agnostic `Rounding`, a domain tactic pack (`aeneas_unwrap`, `soroban_rollback`, `soroban_frame`, `soroban_witness`), reusable security pattern machines (`ReentrancyGuard`, `BalanceDelta`, `ProtocolMachine`), and drop-in `#![no_std]` Rust shims (`soroban-sdk-aeneas-shim`, `stellar-oz-aeneas-shim`, `stellar-macros-aeneas-shim`).
- **One-command project & CI initializer (`scaffold/soroban-lean-init.py`)** to go from a Rust Soroban crate to a verified `#assert_module_standard_axioms` Lean 4 theorem in minutes.

---

## Architecture

### 1. `SorobanLean` (root package — zero external Lean dependencies)
- **`SorobanLean.Host.*`**: Value-level Soroban host semantics (`Storage`, `Auth`, `SourceAccountAuth`, `InvokerAuth`, `DelegatedAccountAuth`, `ClassicAccountAuth`, `SignedAuthorization`, `AuthNonce`, `AuthPayload`, `ContractTtl`, `ContractId`, `ContractCreation`, `AddressExecutable`, `LedgerContext`, `LedgerState`, `Transaction`, `Events`, `Math`, `Int256Codec`, `ScalarCodec`, `SymbolCodec`, `Value`, `RuntimeVal`, `ValueOrder`, `Bytes`, `VectorModel`, `MapModel`, `StrKey`, `MuxedStrKey`, `StellarAsset`, `Sac*`, `Sha256`, `Sha512`, `Keccak256`, `Ed25519`, `Ecdsa`, `Shake`, `ScalarField`).
- **`SorobanLean.SDK.*`**: Typed Soroban SDK surface (`Address`, `Bytes`, `Crypto`, `Events`, `Int256`, `Ledger`, `Map`, `Math`, `Storage`, `Vector`) plus **`StorageCodecs`** (`ValCodec` & `KeyCodec` combinators for `#[contracttype]` unit/tagged enums and field maps with pre-proved round-trip, injectivity, read-after-write frame laws, and collision-freedom against SAC balance, SAC allowance, SAC metadata, and auth-nonce keys).
- **`SorobanLean.OpenZeppelin.*`**: Pre-built OpenZeppelin Stellar `0.8.0` specifications and security theorems:

| Module | OpenZeppelin Stellar `0.8.0` Target | Key Pre-Proved Theorems |
|---|---|---|
| `RoleTransfer` | `stellar_access::role_transfer` | `.temporary` `PendingTransfer` deadline enforcement, cancel semantics, 2-step `transferRole → acceptTransfer`, unauthorized rollback |
| `Ownable` | `stellar_access::ownable` | Once-only `setOwner`, `#[only_owner]` (`withOnlyOwner`) rollback, `renounceOwnership` blocked while transfer pending |
| `AccessControl` | `stellar_access::access_control` | `#[only_admin]` / `#[only_role]` guards, `RoleAdmin` delegation hierarchy, `grantRole` / `revokeRole` / `renounceRole` frame isolation |
| `Math` | `stellar_contract_utils::math` | Scale-agnostic `IsFloor` / `IsCeil` / `IsHalfUp` / `IsTruncate`, `i128_fixed_point` & `i256_fixed_point` (`U256` phantom-overflow decomposition for `\|D\| ≤ 2^128`) |
| `Pausable` | `stellar_contract_utils::pausable` | `pause` / `unpause` transitions, `#[when_not_paused]` (`withWhenNotPaused`) zero-mutation rollback |
| `Upgradeable` | `stellar_contract_utils::upgradeable` | `SchemaVersion` monotonic `migrateToVersion` replay rejection, authorized WASM upgrade |
| `Timelock` | `stellar_governance::timelock` | `MinDelay` enforcement, predecessor DAG ordering, `DONE_LEDGER = 1` permanent anti-replay across all future ledgers |
| `FungibleToken` | `stellar_tokens::fungible` (SEP-41) | Negative-amount rejection, `.temporary` allowance ledger expiry, `transfer` / `transferFrom` / `mint` / `burn` supply conservation, `Capped` invariant |
| `NonFungibleToken` | `stellar_tokens::non_fungible` | Unique `Owner(token_id)`, duplicate-mint rejection, `transfer_clears_approval`, `sequential` ID monotonicity, holder & privileged controller burn |
| `FungibleVault` | `stellar_tokens::vault` (ERC-4626) | `10^offset` virtual shares & `A + 1` virtual assets, `VaultZeroShares` / `VaultZeroAssets` rejection, `i128::MAX - 10^offset` exit-lock prevention, `deposit → redeem` & `mint → withdraw` no-free-money bounds, donation defense, SAC + share conservation |

- **`SorobanLean.ProofAudit`**: `#audit_soroban_theorem`, `#assert_standard_axioms`, and `#assert_module_standard_axioms` gates (mechanically rejecting `sorry`, `admit`, `native_decide`, `Lean.ofReduceBool`, and any non-standard axiom beyond `[propext, Quot.sound, Classical.choice]`).

### 2. `aeneas-bridge/` (Charon + Aeneas Lean 4.28 Bridge, Tactics & Rust Shims)
- **Lean 4.28 `module` Core (`CoreModels`, `SdkModels`, `Rounding`)**: Directly `public import`-able from Aeneas-generated `Types.lean` / `FunsExternal.lean`:
  - `SorobanLeanAeneas.SdkModels`: Canonical `I256` / `U256` (definitionally equal to `HostBridge.I256` / `U256` by `rfl`), `Timepoint`, `Duration`, `Bytes`, `BytesN`, `Vec`, `Map`, `CoreExtras`, and `TraceHook` (`ReadTape`, `BalanceDeltaTape`, `TempLockState` for multi-read/callback entrypoints).
  - `SorobanLeanAeneas.Rounding`: Scale-agnostic `IsFloor`, `IsCeil`, `IsHalfUp`, `IsTruncate` (without baking in protocol-specific fixed-point scales) plus Aeneas `Result` models and specs for OpenZeppelin `i128_fixed_point` and `i256_fixed_point`.
- **Host Correspondence & Conservation (`Types`, `ResultLemmas`, `HostBridge`, `SacConservation`, `CrossContract`, `ConcreteWitness`)**: Proved-once bridges onto `SorobanLean.Host.LedgerState`, multi-party SAC conservation, cross-contract rollback/frame preservation, and `PermissiveCtx` / `WellFormedSacToken` non-vacuity witness steppers.
- **Domain Tactic Pack (`SorobanLeanAeneas.Tactics`)**:
  - `aeneas_unwrap`: Unpacks monadic `Result` binds, `massert`, conditionals, and scalar constructors into flat arithmetic hypotheses.
  - `soroban_rollback`: Discharges unauthorized, paused, negative-input, and insufficient-balance atomic rollback theorems.
  - `soroban_frame`: Discharges storage-slot non-aliasing across durabilities, contract IDs, and `#[contracttype]` tags.
  - `soroban_witness`: Discharges concrete non-vacuity witness bounds (`Fits`, `PermissiveCtx`, distinct IDs, TTL freshness).
- **Security Pattern Machines (`SorobanLeanAeneas.Patterns`)**:
  - `ReentrancyGuard` (`.temporary` lock/unlock envelope + reentry rejection + persistent/instance frame preservation).
  - `BalanceDelta` (pre/post callback SAC balance-delta envelope proving pre-existing protocol reserves can never be swept).
  - `ProtocolMachine` (`execTrace`, `execBatchAtomic`, and `noExternalDrain_trace_master` multi-step adversarial trace induction).
- **Drop-In `#![no_std]` Rust Shims (`aeneas-bridge/rust/`)**:
  - `soroban-host-trait`: Zero-drift `&mut impl SorobanHost` trait.
  - `soroban-sdk-aeneas-shim` & `soroban-sdk-aeneas-macros`: Stand-in for `soroban-sdk` (`#[contract]`, `#[contractimpl]`, `#[contracttype]`, `#[contracterror]`, `#[contracttrait]`, `#[contractevent]`, `I256`/`U256`, `Env`, `storage`, `token`, `Deployer`, etc.).
  - `stellar-oz-aeneas-shim` & `stellar-macros-aeneas-shim`: Stand-in for OpenZeppelin Stellar `0.8.0` (`ownable`, `role_transfer`, `access_control`, `pausable`, `upgradeable`, `timelock`, `math`, `fungible`, `non_fungible`, `vault`, and guard macros `#[only_owner]`, `#[only_admin]`, `#[only_role]`, `#[has_role]`, `#[when_not_paused]`, `#[when_paused]`, `#[default_impl]`).

---

## Scaffolding a New Audit (`soroban-lean-init`)

Bootstrap a complete verification harness (`lakefile.toml`, `Audit.lean`, zero-`sorry` starter theorems + non-vacuity witness, `run.sh` verification gate, and `.github/workflows/lean-verify.yml`) in one command:

```bash
python3 scaffold/soroban-lean-init.py \
  --contract-name my_vault \
  --target-dir ./verification/aeneas \
  --template oz-vault
```

Available templates: `minimal`, `oz-vault`, `oz-token`.

---

## Quick Verification

```bash
# 1. Build SorobanLean, audit all declarations, and run all examples + hygiene checks
python3 scripts/test_public.py

# 2. Test the project scaffold generator
python3 scaffold/test_scaffold.py

# 3. Check & test all 5 Aeneas Rust shim crates
RUSTFLAGS="-D warnings" cargo test --manifest-path aeneas-bridge/rust/Cargo.toml

# 4. Build and axiom-audit the Aeneas Lean bridge
cd aeneas-bridge && lake build && lake env lean SorobanLeanAeneas.lean
```
