# Reading SRBL coverage

A repository result of `satisfied` concerns the selected requirements. Require a separate accounting check in CI after the repository run.

```sh
srbl report "$RUN" --require-accounting --json
```

Check the process exit code. Missing assessments and conditional or open claims prevent success. Even `listed_claims_proved` only covers the listed claims. Check the endpoint inventory, assumptions and exclusions against the intended protocol.

## Count endpoints with replayed claims

After an offline repository run, inspect the endpoint evidence in the generated report.

```sh
jq '.assurance | {total, counts, without_source, endpoints}' "$RUN/repository.json"
```

The denominator is the selected endpoint inventory. Each endpoint counts once per category. A single endpoint may have a source proof, an adapter proof and an open requirement. The endpoint lists identify the corresponding requirement IDs. An endpoint with no requirements appears in `without_source` and in `uncovered`.

Source claims require a locked or matched requirement and a replayed check with statement, proof and frozen claim hashes. They rely on the recorded extraction assumptions. Adapter claims use an explicit abstraction. Model claims require a replayed model receipt. Inferred suggestions alone never earn credit. The report leaves production differential testing unassessed and host and compiled execution correspondence open. Check those separately against the same revision and artifacts.

For CI, require all selected endpoints and every listed requirement to have source evidence. Combine the two flags to enforce accounting separately. These checks read the pinned receipt. Use offline replay first to recheck the proofs.

```sh
srbl report "$RUN" --require-source --json
srbl report "$RUN" --require-source --require-accounting --json
```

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

## Production source and artifact evidence

- [Production ledger extraction](../experiments/host-extraction/README.md) checks two actual host deadline functions against Lean.
- [Compiled ledger guest](../experiments/ledger-reference/README.md) composes that extraction with the decoded SDK model, modeled charges and a checked fixed Wasm body.
- [Export translation](../experiments/wasm/translation/README.md) compares extracted Rust and compiled function bodies for import-free U32 contracts within its supported fragment.

## Interpreting inferred slot claims

When the existing accounting patterns do not match, SRBL can infer linear equalities by computing the affine span of numeric initial states and updates. It uses exact rational coefficients and drops arithmetic guards during inference. The Lean proof checks the proposed equalities together against the guarded transitions. This can miss relationships that hold only under the guards. The hypotheses describe inferred behavior and do not establish user intent.

The generated postconditions describe all modeled fields after a successful call and each returned component. A separate bounded search tries up to 64 histories per transition, using zero and one as argument seeds and at most one intervening successful transition. The final Lean file must prove a selected trace succeeds, including initialization and the returned value when present. A missing witness remains open. Success of one trace does not imply progress from every reachable state.

```sh
python3 cli/test_slot_relations.py
python3 cli/test_slot_witness.py
python3 cli/test_slot_invariants.py
```

## Additional inference and replay

If pattern inference and affine equality inference find no candidate, the repository
workflow searches for weighted linear bounds that hold after initialization and
never decrease on any modeled transition. It can infer upper bounds by reversing
the coefficients. The search uses exact integers, supports at most 32 fields and
limits intermediate enumeration to 256 rays. If the search finds no bound, it
uses nonnegativity for unsigned arithmetic and both width limits for signed
arithmetic. Guards cover intermediate expressions, writes and returns on
successful calls. This fallback permits at most 64
input coordinates including the constant. It cannot infer every guard-dependent
invariant. Run `python3 cli/test_slot_inequalities.py` for Lean replay.

[Stored map replay](../experiments/stored-map/README.md) compares complete map
writes and returned records over mixed calls. [Ledger integration](../experiments/ledger-reference/README.md#compose-abi-and-charge-proofs)
checks the ABI and metering portions of the compiled ledger fixture under explicit
trace assumptions. Neither path grants universal host correspondence.

For reviewed numeric slots the workflow also checks the order of arithmetic
operands, writes and returned values against Charon. Matching inferred frame
and reconciliation claims receive separate Lean statements and replay receipts.
The model assigns distinct indices to named keys and reuses an unchanged
fallback for all other entries. It assumes successful calls and makes no
independent observation of external token balances. These proofs remain
conditional and fail the strict accounting gate. Run
`python3 cli/test_slot_drafts.py` for tuple replay and rejection controls.

## Compare a replayed claim with the production host

For a successful local quota run, use a fresh destination and the exact requirement ID recorded in the run.

```sh
python3 scripts/compat/production_observations.py --run "$RUN" --out "$OBS" \
    --endpoint quota-policy::allowed --claim design-L1
jq '{status, binding, sampled: (.samples | length), out_of_domain}' "$OBS/observations.json"
```

This optional offline check supports arithmetic formulas and typed predicates over two U32 arguments with one U32 result. It checks the repository receipt, the selected source claim, and the digest of the scanned Wasm. Each invocation uses a fresh enforcing-mode host 30.0.1 with the read-only instance and code footprint. On successful returns the harness checks unchanged ledger values and TTLs, no emitted contract events, and exact result XDR. CPU and memory consumption are measurements. Failures are recorded and make the comparison incomplete. Inputs outside the formula domain are listed separately. Matching finite observations do not establish compiler or host equivalence and leave the original repository receipt unchanged.

## Transfer source claims to the scanned Wasm

From a primed checkout, check every selected endpoint and requirement in a trusted local repository run. Use a fresh destination.

```sh
python3 scripts/compat/compiled_claim.py --run "$RUN" --out "$COMPILED" --all --observe
jq '{status, inventory, endpoints_with_all_compiled_claims, claims}' "$COMPILED/report.json"
```

Omit `--observe` to skip finite production tests. To check a single claim use `--endpoint quota-policy::allowed --claim design-L1` instead of `--all --observe`.

The command checks the receipt and Wasm digest and replays the pinned source theorem in a fresh Lean project. It uses that same extracted method to prove agreement with the decoded export and derives a theorem about the returned Wasm word from both proofs. The theorem preserves the formula's domain hypotheses. Each successful claim has a generated `replay/Compiled.lean` and an audited statement hash. A missing requirement, unsupported method, unresolved target or failed proof keeps the batch incomplete. The endpoint list counts an endpoint only when all its listed claims transfer. Optional host observations are reported separately and must also match for the requested batch to pass.

The scope is the host-free two-U32 arithmetic fragment described in [the translation checker](../experiments/wasm/translation/README.md). The proof assumes faithful extraction and canonical arguments, successful instantiation and sufficient resources. It concerns a specific artifact and the checked interpreter. General compiler correctness, metering and production host correspondence remain open.

### Typed conditions and failure results

The compiled checker accepts replayed `SourceRule.selected` claims for the
same two-U32 ABI. It reuses the typed compiler to preserve each guard and
every returned-value constraint, including conjunctions and implications.
For example, the following property requires a trap for zero divisors.

```json
{
  "format": "srbl-spec-v1",
  "properties": [{
    "id": "zero",
    "description": "A zero divisor produces divisionByZero",
    "entrypoints": ["quota-policy::quotient"],
    "typed": {
      "requires": [{"eq": [{"arg": "limit"}, 0]}],
      "fails": "divisionByZero"
    }
  }]
}
```

Lean proves a trap under the guard and checks the specific Aeneas failure
against the operation decoded from the Wasm bytes. Finite execution can
observe only the public host error class `WasmVm.InvalidAction`. Such rows
carry `observation_scope = host_error_class_only`. They cannot distinguish
division by zero from overflow or establish post-trap rollback. A failed
harness process never counts as a matching trap.

### Require all input pairs to be covered

Add `--require-total` to an `--all` compiled check to verify that each
endpoint's proved requirement guards collectively cover every canonical
U32 input pair. Each guard list is a conjunction. Lean checks the disjunction
of these conjunctions in `Domains.lean`. The report records the participating
claim IDs, input witnesses and statement hashes under `input_coverage`.
For every requirement Lean also proves that at least one canonical pair
satisfies its entire guard. Scalar claims reuse the formula example. For
typed claims the checker probes boundary values and nearby integer literals
(up to 64 candidates per argument). A failed search leaves the check open
and does not establish that the guard is contradictory. If Lean cannot
prove coverage, the endpoint remains open and the command exits with code 3.
Coverage may be open for an unsupported arithmetic expression even when the
guards are exhaustive. The check allows overlapping guards. It does not show
that every case is reachable in a production ledger or that a postcondition uniquely determines
the result.

Run `bash experiments/wasm/translation/divmod.sh .srbl/divmod-fresh` to check
both quotient and remainder for positive and zero divisors. See the
[typed specification](../experiments/wasm/translation/divmod.json).
