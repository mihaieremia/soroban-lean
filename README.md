# Soroban Lean

Soroban Lean is a Lean 4 library and a set of audit tools for Stellar smart contracts. It models the Soroban host, selected SDK operations, and the Wasm profile used by Stellar Core 30.0.0. You can prove properties about a contract model and bind a proof to the exact Wasm bytes it describes.

## Quick start

Install Elan and Python 3.10 or later. Elan selects the Lean version in the repository's toolchain file. Run these commands from the repository root. [Elan](https://github.com/leanprover/elan) · [Lean toolchain](lean-toolchain)

```sh
lake build
python3 scripts/coverage.py --check
lake env lean examples/cross-contract-transfer/Proof.lean
```

The last command checks a one-to-one vault's deposit, withdrawal, and rollback against a specified token transfer. [Vault and token proof](examples/cross-contract-transfer/Proof.lean)

## Use the library in a Lean project

Use the same Lean toolchain in your project. Add this dependency to your `lakefile.toml` and adjust the path to your Soroban Lean checkout.

```toml
[[require]]
name = "soroban_lean"
path = "../soroban-lean"
```

Run `lake update`. To pin the package from a Git repository, replace `path` with `git` and set `rev` to a full commit SHA. Import `SorobanLean` for the full library or select the modules you need. This theorem uses the transaction model to show that a failed invocation preserves the initial state.

```lean
import SorobanLean

open SorobanLean.Host

theorem rejected_call_preserves_state {State Request Error : Type}
    (run : State → Request → Except Error (Unit × State))
    (initial : State) (request : Request) (error : Error)
    (rejected : run initial request = .error error) :
    Transaction.step run initial request = (.error error, initial) :=
  Transaction.step_error run initial request error rejected
```

## Examples

- Prove checked U64 addition over the exact Wasm built from a Soroban SDK contract. [Checked credit](examples/checked-credit/README.md)
- Prove deposit accounting and rollback across two linked SDK contracts. The example includes a native-host replay of the same Wasm artifacts. [Linked vault and token](examples/sdk-token-vault/README.md)
- Check a Wasm caller that transfers XLM through the built-in Stellar Asset Contract. [Native SAC fixture](docs/proof-reference.md#check-wasm-calls-to-a-native-stellar-asset-contract)
- Reproduce the model checks, host comparisons, native Rust proofs, and artifact audits. [Proof and fixture reference](docs/proof-reference.md)

## Extract Rust code to Lean

Use Charon and Aeneas to translate selected Rust functions to Lean. The source audit takes a Lean proof and can bind a theorem to a reproducible SDK Wasm build. [Toolchain setup and commands](docs/proof-reference.md#extract-rust-code-to-lean)

## Proof status

The Protocol 30 inventory records 339 targets with model evidence and zero targets with registered production execution correspondence. Run `python3 scripts/coverage.py` for the current inventory totals. [Coverage audit](docs/proof-reference.md#track-coverage)

Read the theorem statement and its report together. The statement specifies the property, inputs, and assumptions. An artifact report identifies the Wasm bytes by SHA-256. Source proofs apply to the translated Rust functions and the external definitions listed in the report. Native replays compare selected executions against the pinned Rust host. Native component proofs cover the routines and effects named in their reports.

The production coverage gate requires a closed Lean theorem relating native and modeled executions for every input and start state in a reviewed target binding. Deployment claims also depend on the deployed code, protocol, and linked contracts matching the proof's assumptions. [Production correspondence](SorobanLean/Production/Correspondence.lean)

## Contribute

Run `python3 scripts/test_public.py` before opening a pull request. The command audits the proof registry and checks the same Lean examples as public CI. Include the theorem name, proof assumptions, pinned inputs, and a command that replays the check. If the proof covers an inventory target, record its scope in [`coverage/proofs.json`](coverage/proofs.json).

## License

Soroban Lean is licensed under the Apache License, Version 2.0. [License](LICENSE) · [Third-party notices](THIRD_PARTY_NOTICES.md)
