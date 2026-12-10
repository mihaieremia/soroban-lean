# Soroban Lean

Prove what a Stellar smart contract does with money and state. For example, check that a fee split accounts for every unit, or that a successful write is visible to the next call.

Soroban Lean supplies reusable models for storage, authorization, tokens, and transactions. Aeneas brings supported Rust code into Lean. The `srbl` CLI runs the extraction, proofs, and contract tests together.

## Try it

Follow the [srbl quickstart](cli/README.md) to run a proof and see its report.

- [Split a fee](examples/fee-split/README.md) starts with one Rust function and proves conservation for every input.
- [Write a limit](examples/storage-contract/README.md) shows what happens across two calls to persistent storage.
- [Model a storage write](examples/storage-update/README.md) starts in Lean and can run without building a contract.

Each proof covers the code and assumptions stated in its report. The Wasm tests show what happened for the calls they exercised.

[Host models](SorobanLean/) · [OpenZeppelin models](SorobanLean/OpenZeppelin/) · [Aeneas bridge](aeneas-bridge/) · [Apache 2.0](LICENSE)
