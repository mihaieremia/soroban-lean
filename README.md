# Soroban Lean

Prove specific properties of Stellar smart contracts in Lean. The `srbl` CLI
builds Soroban contracts, translates supported Rust with Charon and Aeneas,
checks proofs, and runs tests against compiled Wasm.

[Quickstart](docs/tutorials/quickstart.md) · [CLI reference](cli/README.md) · [Documentation](docs/README.md) · [Verification status](docs/verification/QUALIFICATION.md)

**Free to run locally.** No account or AI provider is required. This is a
development build. Each result applies to a named property, implementation
and set of assumptions.

## One-line install (macOS & Linux)

```bash
curl -fsSL https://raw.githubusercontent.com/mihaieremia/soroban-lean/main/install.sh | sh
```

This installs an isolated `~/.srbl/` environment (`SRBL_HOME`, Python venv,
Lean cache, and `~/.srbl/bin/srbl`). After installing, verify and run on any
Soroban repository:

```bash
srbl doctor
srbl repo --workspace /path/to/your-soroban-repo --mode offline --jobs 2 --out ./srbl-report --json
```

## Verify a repository

After [setup](docs/tutorials/quickstart.md), point the installed CLI at a
trusted Cargo workspace with a lockfile. Use a fresh output directory.

```bash
export SRBL_HOME="$PWD"
work=$(mktemp -d)
srbl repo --workspace "$workspace" --out "$work/check"
srbl replay --evidence "$work/check" --offline --out "$work/replay"
```

The [repository workflow](docs/tutorials/repository.md) runs offline by
default. Add `--design` or `--spec` to check independent requirements.
Read `repository.md` for proofs, refutations, open cases and inferred
protocol relationships. An inferred rule describes the implementation.
It cannot establish the developer's intent. The
[qualification results](benchmarks/qualification/RESULTS.md) describe
the initial hybrid benchmark and its limits.

For a contract-wide invariant and explicit implementation dependency checks,
see [strict verification](docs/tutorials/strict.md). The current strict gate
keeps production SDK and host correspondence open.

## Try a proof

With the [toolchain and caches prepared](docs/tutorials/quickstart.md), run
from the repository root.

```bash
export SRBL_HOME="$PWD"
srbl demo fee --json
```

The example splits an amount into a net payment and a fee. For an amount
of 42 and a requested fee of 5, the result must be `(37, 5)`. Reversing the
pair still conserves the total. The [exact fee theorem](examples/fee-split/additional/ExactFee.lean)
also constrains the fee, so it rules out that mistake for every pair of
unsigned 32-bit inputs under the extraction assumptions.

Open the reported run directory for the proof result, assumptions and Wasm
test logs. The [arithmetic evaluations](benchmarks/evals/README.md) show how
12 incorrect implementations passed the sample tests and failed the proof.
Separate Lean proofs establish the counterexamples.

## Use it on your contract

With the [toolchain primed](docs/tutorials/quickstart.md) and `SRBL_HOME`
set to the Soroban Lean checkout, start in a trusted Cargo workspace with
its lockfile committed.

```bash
srbl verify --auto --workspace . --jobs 2 --json
```

[Automatic source verification](docs/tutorials/automatic.md) extracts supported
native Rust methods, proposes exact behavior, challenges the statements and
replays Lean proofs in fresh projects. Read `README.md` and `source.json`
in the output directory. Inferred properties describe the implementation.
Use `--rules` to check independent requirements, or `--storage-manifest`
for a [prepared persistent storage project](docs/tutorials/storage-auto.md).

For an inventory and a package-specific qualification plan, run

```bash
srbl pipeline --workspace . --json
```

A successful inventory without a plan returns exit code **3**. Read
`pipeline.json` and `intake/plan.json` in the reported directory for endpoints,
translation gaps and open questions. Supply [formal properties](docs/tutorials/formal-spec.md)
or [stateful adapters](docs/tutorials/storage-policy.md) and rerun with
`--plan PLAN.json`. The [workspace pipeline](docs/tutorials/pipeline.md)
checks every contract twice, compares the results and reports adapter
assumptions separately. The command needs no human sign-off.

All 200 protocol 30 imports have [Lean references](docs/MODEL_COVERAGE.md).
These cover decoded operations with explicit limits. Arbitrary Rust
extraction, proof search and production runtime equivalence remain incomplete.

For a complete example outside this checkout, [check a quota rule twice](docs/tutorials/consumer.md).
Or [check fee rounding](docs/tutorials/consumer.md#prove-how-a-percentage-fee-rounds)
and replay a contradictory requirement. For stateful contracts, start with
[policy drafts](docs/tutorials/policies.md) and [host imports](docs/MODEL_COVERAGE.md#inspect-host-imports).
A draft stays open until a proof connects it to the implementation.

## Choose the evidence you need

| Question | Example | What the result covers |
| --- | --- | --- |
| What does a state update guarantee? | [Storage model](examples/storage-update/README.md) | A Lean definition, usable without a Rust build |
| Does a write affect the next read? | [Storage contract](examples/storage-contract/README.md) | Extracted code with modeled host calls |
| Do two calls commit or roll back together? | [Two counters](examples/two-contract/README.md) | A model and separate tests on two Wasm binaries |
| What happens for every supported input to these exact bytes? | [Fee split](experiments/wasm/README.md) · [Increment](experiments/wasm/increment/README.md) | Individual exports under restricted execution models |
| What event follows authorization? | [Announcement](experiments/wasm/announce/README.md) | One optimized export with a modeled host and explicit capacity limits |

A successful translation supplies proof material. A passing Wasm test covers
the calls it executed. A failed proof can mean the proof is unfinished.
Read the [evidence guide](docs/verification/CONTRACT.md) before interpreting
any of these as a guarantee about a contract.

## Explore the repository

- [Host and SDK models](SorobanLean/) · [OpenZeppelin models](SorobanLean/OpenZeppelin/) · [Rust bridge](aeneas-bridge/)
- [Agent-assisted proofs](docs/agent/README.md) · [Independent review](docs/verification/REVIEW.md) · [Offline replay](docs/tutorials/offline-bundle.md)
- [External property panel](benchmarks/registry/README.md) · [Compatibility tests](baseline/README.md) · [Release history](docs/RELEASE.md)

[Apache 2.0](LICENSE) · [Third-party notices](THIRD_PARTY_NOTICES.md)
