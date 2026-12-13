# Reading SRBL coverage

A repository result of `satisfied` concerns the selected requirements. Require a separate accounting check in CI after the repository run.

```sh
srbl report "$RUN" --require-accounting --json
```

Check the process exit code. Missing assessments and conditional or open claims prevent success. Even `listed_claims_proved` only covers the listed claims. Check the endpoint inventory, assumptions and exclusions against the intended protocol.

## Reproduce the inventories

```sh
python3 scripts/compat/sdk_inventory.py --out "$FIRST"
python3 scripts/compat/sdk_inventory.py --out "$SECOND" --lock "$FIRST/Cargo.lock"
python3 scripts/compat/sdk_inventory.py --out "$GUEST" --target wasm32v1-none --features alloc,docs,hazmat
python3 scripts/compat/sdk_inventory.py --out "$HOST_ALL" --features alloc,docs,hazmat,testutils
srbl host --json > host.json
```

Use new output directories. Rustdoc describes one target and feature selection per run. It omits hidden items. Wasm excludes testutils. Neither a public declaration nor a reference to a Lean definition earns proof credit. Inspect `binding_obligations` for the required stages of each protocol 30 import. Guest ABI, metering and production refinement apply to all 200.

## What the checked models establish

- Enum codecs and nested maps provide typed operations and update laws for supported representations. Each extracted Rust use still needs a matching representation.
- Settlement histories relate modeled storage changes and wallet movements. Applying the result requires establishing the transition conditions for every reachable endpoint, including failure paths. A wallet model needs separate correspondence with the invoked token contract.
- Endpoint postconditions can relate arguments and returned values to pre-state and post-state after any modeled history. Success implications alone do not prove reachability.
- The byte refinement compares 12 decoded operations with a manually transcribed reference and modeled charges. Rust extraction and verification of charge traces remain open.
- Meter refinement covers supplied charges. Production cost selection and refunds require further evidence.
- The Wasm expression compiler proves preservation for nested checked U32 addition, min, max and bitwise AND and OR under its byte interpreter. General compiler correctness and production execution remain open.

Finite differential observations can check agreement on recorded inputs. Universal correspondence requires proofs for every admitted input and state, including errors and observable effects.

## Check named record conversion

The SDK 30 macro orders field names and decodes with sparse map unpack. The Lean proof connects a scan over sorted symbol maps to lookup and then to typed record decoding. Use `ValCodec.sdkOption` for the SDK Void representation when the inner codec excludes Void. The older `ValCodec.option` uses a separate vector encoding.

Run the paired Rust examples in a fresh directory using the default Linux inventory above.

```sh
work=$(mktemp -d)
mkdir "$work/src"
cp "$FIRST/Cargo.toml" "$FIRST/Cargo.lock" "$work/"
cp experiments/struct-reference/main.rs "$work/src/"
cargo run --offline --locked --manifest-path "$work/Cargo.toml"
lake build SorobanLean.SDK.StructCodec
lake env lean tests/host/StructCodec.lean
```

The Rust check exercises 24 combinations against the SDK macro and native host. The Lean examples check representative conversions and the general round trip. This does not verify macro expansion, host admission, guest memory or metering.
