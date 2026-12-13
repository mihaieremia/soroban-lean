# Soroban Lean documentation

## Start here

| I want to… | Read |
| --- | --- |
| Install the CLI and check a contract | [Quickstart](tutorials/quickstart.md) |
| Write a Lean proof without the contract toolchain | [Storage model](../examples/storage-update/README.md) |
| Verify my own Rust package | [Contract workflow](../cli/README.md#bring-your-own-contract) |
| Inventory a repository, check requirements and replay in CI | [Repository verification](tutorials/repository.md) |
| Mix JSON, design text and reviewed proposals | [Hybrid workflow](tutorials/hybrid.md) |
| Inspect assumptions behind inferred protocol relationships | [Accounting](tutorials/accounting_inference.md) and [protocol observations](tutorials/protocol.md) |
| Compare the initial hybrid and Lusterna trials | [Qualification results](../benchmarks/qualification/RESULTS.md) |
| Check every package in a workspace | [End-to-end pipeline](tutorials/pipeline.md) |
| Generate a proof of a custom Lean rule | [Formal specifications](tutorials/formal-spec.md) |
| Compare storage calls with the protocol 30 host | [Storage replay](../experiments/wasm/storage30/README.md) |
| Repeat a proof automatically | [Qualification receipts](tutorials/qualification.md) |
| Connect stateful drafts to extracted methods | [Storage policy](tutorials/storage-policy.md) |
| Prove a nested expression or check a counterexample | [Arithmetic formulas](tutorials/formulas.md) |
| Compare the compiled fee example with the protocol 30 host | [Host replay](../experiments/wasm/host30/README.md) |
| Check a quota rule and pin the wheel in CI | [Consumer guide](tutorials/consumer.md) |
| Draft storage, authorization, context and financial rules | [Policy templates and offline agents](tutorials/policies.md) |
| Check floor and ceiling charges | [Percentage fee](tutorials/consumer.md#prove-how-a-percentage-fee-rounds) |
| Map Wasm imports to Lean models | [Host inventory](MODEL_COVERAGE.md#inspect-host-imports) |
| Turn a written rule into a theorem | [Plan and check a requirement](../cli/README.md#plan-and-check-a-requirement) |
| Use an agent without giving it approval authority | [Advisory sessions](agent/README.md) |
| Interpret results and exit codes | [Evidence contract](verification/CONTRACT.md) |
| Require review in CI | [Independent review](verification/REVIEW.md) |
| Reproduce an exact check on another machine | [Offline bundles](tutorials/offline-bundle.md) |

## Examples by problem

- **Arithmetic.** Compare [conservation](../examples/fee-split/README.md) with
  [exact fee calculation](../examples/fee-split/additional/ExactFee.lean).
  The [evaluation suite](../benchmarks/evals/README.md) includes false claims,
  an unfinished proof and a correct implementation.
- **State.** Follow a [persistent limit](../examples/storage-contract/README.md)
  through writes and reads, then inspect [key isolation and rollback](../examples/storage-contract/additional/README.md).
- **Composition.** Compare [two-contract observations](../examples/two-contract/README.md)
  with the separate guarantees of the Lean model. Check the
  [linked Rust decisions](../examples/two-contract/linked/README.md) for a shared transaction model.
- **Library reuse.** Connect a [vault quote](../examples/oz-vault-audit/quote/README.md)
  to the [OpenZeppelin models](../SorobanLean/OpenZeppelin/).
- **Compiled code.** Start with the [arithmetic fragment](COMPILED_EVIDENCE.md).
  The [fee](../experiments/wasm/README.md) and [Increment](../experiments/wasm/increment/README.md)
  checkers cover different artifacts, domains and host assumptions.
  [Announcement](../experiments/wasm/announce/README.md) adds authorization and events.

## Scope and maintenance

The [qualification report](verification/QUALIFICATION.md) records measured
results and pending independent review. The [translation benchmark](../benchmarks/README.md)
counts endpoints. The [property panel](../benchmarks/registry/README.md)
counts requirements. [Reproduce the panel](../benchmarks/recheck/README.md)
to compare proof and artifact identities across runs.

[CLI commands](../cli/README.md) · [Model coverage](MODEL_COVERAGE.md) ·
[Demo timings](verification/DEMO.md) · [Migration notes](RELEASE.md) ·
[Candidate results](verification/NEXT.md#candidate-results) · [Implementation ledger](verification/README.md) · [Original engineering plan](VERIFICATION_PLAN.md)
