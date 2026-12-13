# Verify a Cargo workspace from source

See [checkpointed runs and JSON invariants](workflow.md) for a runnable two-method example.

Use a trusted project with a Cargo lockfile and the [primed toolchain](quickstart.md).
Cargo builds and supplied Lean propositions can execute local code. The CLI
sets Cargo offline and restricts Git transports to local files. It does not
sandbox the build. No agent account or upload is needed.

From the Soroban Lean checkout with the installed wheel active, run

```bash
export SRBL_HOME="$PWD"
work=$(mktemp -d)
srbl verify --auto --workspace examples/fee-split/contract \
  --out "$work/first" --json > "$work/first.json"
jq '.coverage, .packages[].endpoints[].goal' "$work/first.json"
srbl verify --auto --workspace examples/fee-split/contract \
  --expect "$(jq -er .sha256 "$work/first.json")" --out "$work/repeat" --json
```

For another workspace replace the path. Set `--jobs 2` to check two methods
or properties concurrently. The default is one worker. Output must be fresh.
Omitting `--out` creates a run under `.srbl/runs` in the current directory.
Each run includes a Markdown overview, `source.json`, the Cargo and ABI
inventory in `scan/report.json` and per-property evidence under `proofs/`.

## What gets proved

The scanner builds the workspace, enumerates Wasm exports and connects
each method to a native Rust dispatcher. Charon extracts the selected
method again using the real SDK dependency. Aeneas generates a Lean
module. The driver checks source spans and the static call graph. It
declines ambiguous targets, missing bodies and unresolved calls. The
only automatic external type in this path is an unused environment,
represented by Unit. A working v1 project, proof file and custom Wasm
regression are unnecessary for these methods.

The proposer recognizes pure functions over Boolean and signed or unsigned
32-, 64- and 128-bit arguments, including selected branches, comparisons,
arithmetic, capped splits and rounded fees. Arithmetic claims can require
bounds on intermediate results. Read the goal, hypotheses and witness in
the report and `Signatures.lean`. An inferred rule describes observed source
structure. A proof of that rule cannot confirm business intent.

## Supply independent requirements

Use this format for the [quota fixture](../../tests/fixtures/quota/src/lib.rs).
Each entry may be one rule or a nonempty array. Rules replace inference for
that endpoint. Unlisted methods still count and use inference.

```json
{
  "format": "srbl-source-rules-v1",
  "packages": {
    "quota-policy": {
      "allowed": [
        {"source": "Return exactly the smaller value", "operation": "min"},
        {
          "source": "Applying the limit twice has no additional effect",
          "proposition": "∀ (env : soroban_sdk.env.Env) (x y : Std.U32), {root} env x y ⦃ r => r.val ≤ y.val ∧ {root} env r y = ok r ⦄"
        }
      ]
    }
  }
}
```

Save as `rules.json` and pass `--rules rules.json`. The available operations
are `min`, `max`, `add`, `sub`, `mul`, `expr` with a [formula](formulas.md),
and `fee-floor` or `fee-ceiling` with an integer `denominator`. A trusted
Lean proposition uses `{root}` for the extracted method. Its theorem type
is fixed before proof search. Keep the proposition self-contained. Local
helper definitions can cause the challenge to decline a statement.

The [regression runner](../../scripts/compat/automatic.sh) prepares the
fixture and exercises both requirements and an alternate rule.

## Independent checks

The specification checker flags patterns including contradictory premises
and ignored outputs. A Lean challenge abstracts the method, then attempts
to establish the same claim for an arbitrary implementation. For supported
postconditions it also substitutes an arbitrary return value. Successful
challenges block credit. These bounded tests cannot establish non-vacuity
or intent in general.

The driver tries a generated proof or up to five [repair attempts](repair-search.md).
It compares the elaborated theorem to the separately checked signature and
checks the permitted axioms. A fresh Lake project replays the generated
model and proof with shared cached dependencies. For selected arithmetic
rules a separate proof of the negation can establish a refutation. Failure
to prove a rule alone leaves it open.

For a [locked persistent u32 project](storage-auto.md), add
`--storage-manifest examples/storage-contract/srbl.json` and select
`--workspace examples/storage-contract/contract`. This runs two full
adapter checks. The report keeps `checked_under_adapter` separate from
`proved_under_assumptions`.

For methods whose opaque calls all refer to supported vector, map and byte
modules, the driver tries the [collection SDK bridge](../../aeneas-bridge/COLLECTIONS.md).
It keeps the original method body, substitutes the SDK dependency in a
temporary Cargo crate, matches source spans, checks external signatures
and reports `checked_under_adapter` on success. Automatic inference recognizes
prepending and removing an item, reading the first map key or value, taking the
last byte, widening the last byte of a fixed-size buffer, selected vector
reads and pops, and length and emptiness queries. Other
supported methods can take an explicit Lean proposition. The adapter assumes
valid handles, decodable values, sufficient resources and ordered maps.
Projects with active features or unsupported dependencies remain blocked.

| Exit | Meaning |
|---|---|
| 0 | All inventoried endpoints met their selected obligations in the reported models |
| 1 | Lean checked a refutation |
| 2 | Invalid input or an execution error |
| 3 | Incomplete inventory, unsupported translation, missing rule, blocked statement or open proof |
| 4 | Input or expected receipt changed |

A successful receipt binds workspace source hashes, tool versions, model
and proof hashes, claims, assumptions, ABI and Wasm inventory. Rerunning
with `--expect` repeats extraction too. Paths in generated code can make a
receipt machine-specific. The native build can differ from target-specific
Wasm code. General compiler correctness, complete execution costs and
deployed behavior remain open. See [restricted Wasm proofs](../../experiments/wasm/checked/README.md)
and [host coverage](../MODEL_COVERAGE.md).
