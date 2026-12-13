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
srbl host --json > host.json
```

Use new output directories. Rustdoc describes the default features on one host target. It omits Wasm-only APIs, hidden items and other feature combinations. Neither a public declaration nor a reference to a Lean definition earns proof credit. Inspect `binding_obligations` for the required stages of each protocol 30 import. Guest ABI, metering and production refinement apply to all 200.

## What the checked models establish

- Enum codecs and nested maps provide typed operations and update laws for supported representations. Each extracted Rust use still needs a matching representation.
- Settlement histories relate modeled storage changes and wallet movements. Applying the result requires establishing the transition conditions for every reachable endpoint, including failure paths. A wallet model needs separate correspondence with the invoked token contract.
- Meter refinement covers supplied charges. Production cost selection and refunds require further evidence.
- The Wasm arithmetic proof covers a restricted checked U32 addition fragment. General compiler correctness and production execution remain open.

Finite differential observations can check agreement on recorded inputs. Universal correspondence requires proofs for every admitted input and state, including errors and observable effects.
