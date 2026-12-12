# Check a Cargo workspace end to end

`srbl pipeline` inventories every contract in one trusted Cargo workspace,
builds its Wasm and compares the ABI with fresh proof runs. A plan selects
the properties and evidence to check for each package. The command works
offline with the [installed wheel and primed toolchain](quickstart.md).
Builds and tests execute local project code.

## Run the fee example

From the repository root, use a fresh output directory for each invocation.

```bash
set -eu
work=$(mktemp -d)
jq -n --arg root "$PWD/examples" '{
  format: "srbl-pipeline-v1",
  packages: {
    "fee-split-contract": {
      manifest: ($root + "/fee-split/exact-fee.json"),
      goals: ($root + "/verification/fee.goals.json")
    }
  }
}' > "$work/fee-plan.json"
srbl pipeline --workspace examples/fee-split/contract \
  --plan "$work/fee-plan.json" --out "$work/fee" --json > "$work/fee.json"
jq '{status,coverage,sha256}' "$work/fee/pipeline.json"
jq '.packages["fee-split-contract"] | {endpoints,host,qualification}' "$work/fee.json"
```

The `split` endpoint has a universal proof on the extracted implementation
and a separate sampled Wasm regression. The two
[qualification runs](qualification.md) live under
`qualify/fee-split-contract/{first,repeat}`. The command checks each run's
package identity, Cargo manifest, lock digest, complete ABI and Wasm digest
against the workspace inventory. The aggregate SHA-256 binds the member
inventory, Cargo lock digest, ABIs, host import reports including Wasm hashes,
evidence scopes and package receipts. Temporary directories and build timings
do not enter this digest.

To require the same aggregate receipt on a later run, pass its digest with
`--expect`. Changing the set of members or the proof scope can change the
receipt even when an individual theorem stays the same.

```bash
srbl pipeline --workspace examples/fee-split/contract --plan "$work/fee-plan.json" \
  --expect "$(jq -er .sha256 "$work/fee/pipeline.json")" --out "$work/repeat" --json
```

## Start with a new workspace

Omit `--plan` to see the gaps. A successful inventory with no package
bindings returns 3. Use a Cargo workspace root or member directory.
The command examines the entire workspace with default Cargo features.

```bash
status=0
srbl pipeline --workspace "$workspace" --soroban-lean "$PWD" \
  --out "$work/inventory" --json > "$work/inventory.json" || status=$?
test "$status" -eq 3
jq '{members,package_counts,coverage,diagnostics}' "$work/inventory.json"
jq '.packages[] | {inventory,blockers,diagnostics,endpoints}' "$work/inventory.json"
```

Inspect `intake/scan/report.json` for extraction logs and
`intake/plan.json` for draft bindings, templates and open questions.
`--soroban-lean` optionally enables SDK shim extraction during intake.
A successful translation alone leaves the endpoint unqualified.

Use [the contract workflow](../../cli/README.md#bring-your-own-contract)
to prepare manifests and [explicit Lean propositions](formal-spec.md) for
new contracts. Add an entry to `packages` for every Cargo package with
a contract target. Use Cargo package names as keys. Paths are absolute or
relative to the plan file. For example, a workspace can combine these
two kinds of evidence.

```json
{
  "format": "srbl-pipeline-v1",
  "packages": {
    "quota-policy": {
      "manifest": "quota.json",
      "goals": "formal/goals.json",
      "formal_spec": "generated/formal-spec.json"
    },
    "limits": {
      "manifest": "limits/srbl.json",
      "bridge": "limits/bridge.json"
    }
  }
}
```

- A `manifest` and `goals` binding accepts optional `formal_spec`,
  `signatures`, `artifact`, `certificate`, `expect` and `require`.
  `expect` pins the package qualification receipt. `require` is an array
  of extra evidence scopes. A certificate requires an artifact. Each
  endpoint needs a goal requesting `extracted_source` or `wasm_export`
  directly or through `require`. All requested evidence must pass.
- A `manifest` and `bridge` binding checks fresh generated stateful
  propositions twice. Both runs must agree on their receipt, package,
  artifact and ABI. The supplied adapters and modeled effects stay in
  the assumptions. Package qualification does not prove interactions
  between contracts.

## Repeat the storage example

```bash
python3 scripts/compat/storage_policy.py --write-bridge "$work/bridge.json"
jq -n --arg manifest "$PWD/examples/storage-contract/srbl.json" '{
  format: "srbl-pipeline-v1",
  packages: {"storage-contract": {manifest: $manifest, bridge: "bridge.json"}}
}' > "$work/storage-plan.json"
srbl pipeline --workspace examples/storage-contract/contract \
  --plan "$work/storage-plan.json" --out "$work/storage" --json > "$work/storage.json"
jq '{status,coverage,receipts:[.packages["storage-contract"].stateful[].sha256]}' "$work/storage.json"
```

Expect `qualified_under_adapter` with three `adapter_endpoints` and zero
`qualified_endpoints`. Inspect the [storage obligations](storage-policy.md)
and the two proof directories under `stateful/storage-contract/`.

## Interpret the result

Exit 0 means every contract met its declared scope. The status is
`qualified_under_adapter` when any package uses a stateful bridge and
`qualified` otherwise. Exit 1 indicates a refutation, 2 an input or tool
error, 3 incomplete evidence and 4 a changed subject or mismatched receipt.
If packages disagree, precedence is 2, 4, 1, 3, 0. Check each package's
diagnostics and nested evidence to see all outcomes.

`known_endpoints` counts only discovered ABI entries. Build and interface
failures contribute to `unknown_packages` and block qualification. Members
without a contract target appear separately as `non_cdylib`. An unknown,
unmapped or mismatched host import also blocks qualification. Even when
every import has a [Lean reference](../MODEL_COVERAGE.md#inspect-host-imports),
production runtime correspondence remains open.
