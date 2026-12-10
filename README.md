# Soroban Lean

**Lean 4 building blocks for verifying Stellar Soroban smart contracts.**

Soroban Lean helps builders state and prove properties that should hold across contract calls, such as token conservation, authorized state changes, storage isolation, and rollback on failure. It provides reusable Soroban models and proof tools so each project can focus on its own contract logic.

## What it provides

- [Soroban host and SDK models](SorobanLean/) for storage, authorization, tokens, transactions, and cross-contract calls.
- [Reusable contract proofs](SorobanLean/OpenZeppelin/) for common OpenZeppelin Stellar components, including access control, tokens, and vaults.
- An [Aeneas bridge](aeneas-bridge/) for bringing Rust contract logic into Lean and connecting it to the Soroban models.
- [Examples](examples/) and a [project scaffold](scaffold/) with a proof runner and CI workflow template.

## Why use it

Tests check selected executions. Lean can prove a stated property for every execution covered by its model and assumptions. This is especially useful for accounting, permissions, and sequences of calls where a missed edge case can affect funds.

A proof of a model does not automatically prove that deployed Wasm has the same behavior. Builders should make the link between contract code, host effects, and proof assumptions explicit.

## Get started

From a clone of this repository, generate a starter verification suite in your contract project:

```bash
python3 scaffold/soroban-lean-init.py \
  --contract-name my-contract \
  --target-dir ../my-contract/verification/aeneas \
  --template minimal

cd ../my-contract/verification/aeneas
./run.sh
```

The scaffold creates starter Lean proofs and a proof runner. Replace the starter properties with your contract's invariants, then use the [examples](examples/) and [Aeneas bridge](aeneas-bridge/) when you need to connect Rust behavior to the host model. To enable GitHub Actions, copy the generated workflow into your project's root `.github/workflows/` directory. `oz-token` and `oz-vault` templates are also available.

For a first proof, follow the [storage update example](examples/storage-update/README.md): one modeled endpoint, five properties, and a single Lean command to check them. The walkthrough also explains what is needed to connect those proofs to Rust contract source.

For a proof of an actual Rust endpoint, see the [source-linked fee split contract](examples/fee-split/README.md). Its gate builds the contract, checks the Wasm endpoint, regenerates Aeneas Lean from the same Rust file, and proves conservation.

The [source-linked storage example](examples/storage-contract/README.md) connects an extracted Rust write core to the persistent-storage model and proves read-after-write across calls. It documents the remaining SDK-to-host correspondence assumption.

To check this repository itself, run `python3 scripts/test_public.py` from its root.

Licensed under [Apache 2.0](LICENSE).
