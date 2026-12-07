# soroban-lean

Lean 4 formal verification library for Stellar Soroban smart contracts.

`soroban-lean` provides a pure, value-level Lean 4 specification of Soroban host and SDK semantics—covering authorization, storage isolation & TTL, Stellar Asset Contract (SAC) token conservation, atomic transaction rollback, cross-contract composition, event emission, and core cryptography—paired with an Aeneas bridge (`aeneas-bridge/`) so Rust contracts can be extracted to Lean 4 and formally verified end-to-end without reasoning over compiled Wasm bytes or VM linear memory.

## Architecture

1. **`SorobanLean` (root package, zero external Lean dependencies)**
   - `SorobanLean.Host.*`: Value-level Soroban host semantics (`Storage`, `Auth`, `SourceAccountAuth`, `InvokerAuth`, `DelegatedAccountAuth`, `ClassicAccountAuth`, `SignedAuthorization`, `AuthNonce`, `AuthPayload`, `ContractTtl`, `ContractId`, `ContractCreation`, `AddressExecutable`, `LedgerContext`, `LedgerState`, `Transaction`, `Events`, `Math`, `Int256Codec`, `ScalarCodec`, `SymbolCodec`, `Value`, `RuntimeVal`, `ValueOrder`, `Bytes`, `VectorModel`, `MapModel`, `StrKey`, `MuxedStrKey`, `StellarAsset`, `Sac*`, `Sha256`, `Sha512`, `Keccak256`, `Ed25519`, `Ecdsa`, `Shake`, `ScalarField`).
   - `SorobanLean.SDK.*`: Typed Soroban SDK surface (`Address`, `Bytes`, `Crypto`, `Events`, `Int256`, `Ledger`, `Map`, `Math`, `Storage`, `Vector`).
   - `SorobanLean.ProofAudit`: `#audit_soroban_theorem` and `#assert_standard_axioms` gates (rejects `sorry`, `admit`, `native_decide`, and custom axioms).

2. **`aeneas-bridge/` (Aeneas + Mathlib bridge & reusable Rust shims)**
   - `SorobanLeanAeneas`: Lean 4 bridge requiring `SorobanLean` + pinned `aeneas`, providing canonical Aeneas external models (`I256`, `U256`, `Address`, `Env`, `Storage`, `Events`, `TokenClient`), proved-once host arithmetic/rounding correspondence theorems, `CoreModels`, `soroban_discriminant`, and `Audit`.
   - `aeneas-bridge/rust/soroban-host-trait`: `#![no_std]` `&mut impl SorobanHost` trait for zero-drift extraction of adoptable contracts.
   - `aeneas-bridge/rust/soroban-sdk-aeneas-shim`: Reusable `#![no_std]` `soroban_sdk` stand-in supporting both `&Env` (pure math/IRM) and `&mut Env` (stateful entrypoint) extraction.
   - `aeneas-bridge/scripts/check_standins.py` & `qualify_discriminants.py`: Mechanical drift checking against production Rust and multi-crate Lean import support.

## Quick Verification

```bash
# Build SorobanLean and run all examples + hygiene checks
python3 scripts/test_public.py

# Check the Aeneas Rust bridge crates
cargo check --manifest-path aeneas-bridge/rust/Cargo.toml

# Build the Aeneas Lean bridge
cd aeneas-bridge && lake build
```
