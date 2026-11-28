# Soroban Lean

Soroban Lean is an importable Lean 4 library for reasoning about Stellar smart contracts. The initial target is the Soroban host and Wasm profile used by Stellar Core 30.0.0.

## Build and check proofs

Use the Lean toolchain in `lean-toolchain` and Python 3.10 or later.

```sh
lake build
python3 scripts/coverage.py --check
```

Import `SorobanLean` for the full library or import individual modules. `SorobanLean.SDK.Math` and `SorobanLean.SDK.Storage` reuse the host math and storage models. `SorobanLean.Host.Auth` models invocation matching for one selected authorization tracker. `SorobanLean.Wasm.Integer` and `SorobanLean.Wasm.Memory` provide theorems on decoded operands.

## Track coverage

`coverage/protocol-30.json` records the upstream source hashes and the targets derived from those sources. It tracks the guest host imports, native Stellar Asset Contract handlers, top-level host operations, and operator kinds in the accepted Wasm feature profile. Regenerate it with `scripts/generate_inventory.py` and the four upstream inputs listed in the manifest.

```sh
python3 scripts/coverage.py --missing
python3 scripts/coverage.py --require-complete
```

Register model-level evidence in `coverage/proofs.json`. Each entry names the target and the Lean theorems that cover it. The checker builds the Lean library, finds each registered theorem, and checks its axiom dependencies. The full-coverage gate requires execution evidence for every eligible target. Model evidence covers decoded operations and selected VM transitions. Protocol correspondence to Stellar's Rust implementation remains open.

## Run the checked-credit Wasm

Build the fixture, Lean runner, and pinned host oracle.

```sh
(cd examples/checked-credit && stellar contract build --locked)
lake build soroban-vm
cargo build --locked --manifest-path tools/host-oracle/Cargo.toml
python3 scripts/test_vm.py \
	--wasm examples/checked-credit/target/wasm32v1-none/release/checked_credit.wasm \
	--oracle tools/host-oracle/target/debug/soroban-host-oracle \
	--lean .lake/build/bin/soroban-vm
```

The Lean runner loads the binary, checks Wasm types and the Soroban interface version, links the supported imports, and executes the named export. It implements the Soroban U64 ABI and the two U64 object imports used by the fixture. The script compares result values and overflow traps against the exact host revision in the coverage inventory.

The Lean runner uses a step limit and configured allocation caps. Stellar CPU and memory accounting and the remaining host imports need their own execution and correspondence proofs.

## Extract Rust code to Lean

Install a matching Charon and Aeneas pair. The tested release pin for both tools is [nightly-2026.11.12-0d21a9e](https://github.com/AeneasVerif/aeneas/releases/tag/nightly-2026.11.12-0d21a9e). Use the Rust toolchain in the release bundle.

```sh
(cd examples/checked-credit && stellar contract build --locked)
python3 scripts/extract.py \
	--manifest examples/checked-credit/Cargo.toml \
	--output .soroban-lean/credit \
	--name CreditProof \
	--root checked_credit::credit_amount \
	--cargo-arg=--locked \
	--charon /path/to/charon \
	--aeneas /path/to/aeneas \
	--bridge examples/checked-credit/Bridge.lean \
	--theorem CreditProof.Bridge.credit_amount_matches_host \
	--wasm examples/checked-credit/target/wasm32v1-none/release/checked_credit.wasm \
	--check
```

Extraction builds Rust inputs. Run it on a checkout you trust or inside an isolated worker. Charon produces LLBC and Aeneas generates Lean. The output package imports the generated code and `SorobanLean`. Supply `--external-models` when Aeneas emits templates for foreign definitions. Supply `--bridge`, `--theorem`, and `--check` to import and audit a proof that relates generated code to a Soroban Lean theorem.

The extraction report records source and tool inputs and distinguishes generation from a successful Lean build. Use `--wasm` to record a release artifact's hash. A source-model theorem has source-model scope until an execution correspondence proof connects it to that artifact.
