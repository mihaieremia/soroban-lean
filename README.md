# Soroban Lean

Prove what a Stellar smart contract does with money and state. For example, check that a fee split accounts for every unit, or that a successful write is visible to the next call.

Soroban Lean supplies reusable models for storage, authorization, tokens, and transactions. Aeneas brings supported Rust code into Lean. The `srbl` CLI runs the extraction, proofs, and contract tests together.

## Try it

Follow the [srbl quickstart](cli/README.md) to run a proof and see its report. The [development workflow](docs/verification/README.md) covers offline demos, agent drafts, scoped checks, repeatable project trials and restricted Wasm proofs.

- [Split a fee](examples/fee-split/README.md) starts with one Rust function and proves conservation for every input.
- [Write a limit](examples/storage-contract/README.md) shows what happens across two calls to persistent storage.
- [Model a storage write](examples/storage-update/README.md) starts in Lean and can run without building a contract.

Each proof covers the code and assumptions stated in its report. The Wasm tests show what happened for the calls they exercised.

[Host models](SorobanLean/) · [OpenZeppelin models](SorobanLean/OpenZeppelin/) · [Aeneas bridge](aeneas-bridge/) · [Apache 2.0](LICENSE)

## From inventory to a reviewed claim

Use [srbl plan](cli/README.md#plan-and-check-a-requirement) to connect a scan
and written requirements to draft Lean propositions. Review the bindings,
signatures and proof before locking the theorem types. In CI, `srbl verify
--review reviewed.json` checks the evidence against a separately reviewed record.

- [Exact fee](examples/fee-split/additional/ExactFee.lean) checks the charged amount and a rounded fee model.
- [Two keys](examples/storage-contract/additional/README.md) shows storage isolation and rollback in Lean.
- [Vault quote](examples/oz-vault-audit/quote/README.md) connects a local extracted Rust calculation to the shared vault model.
- [Two contracts](examples/two-contract/README.md) checks model proofs and Wasm cross-call regressions.

See [model coverage](docs/MODEL_COVERAGE.md), [compiled evidence](docs/COMPILED_EVIDENCE.md)
and [compatibility checks](baseline/README.md) for what each stage establishes.
The [release notes](docs/RELEASE.md) cover migration, CI and measured scope.
