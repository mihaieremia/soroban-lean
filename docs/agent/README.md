# Agent-assisted verification

Use an agent to propose statements or tactics. Keep requirement approval and
proof checking separate. You can run every example here without a provider
account.

## Preview a session

After the [quickstart](../tutorials/quickstart.md), run from the repository root.

```bash
work=$(mktemp -d)
srbl assist --manifest examples/fee-split/exact-fee.json \
  --property exact-fee --out "$work/preview" --json
```

Expect `status` to be `draft`, `calls` to be zero and `review` to be
`required`. Inspect the prompts for drafting, translation, formalization,
proof and review. For deterministic local responses add `--fixture FILE`
with a JSON object containing text for `draft`, `translation`,
`formalization`, `proof` and `review`. Use a new output directory.

## From a draft to a checked claim

1. Run [`srbl start`](../../cli/README.md#bring-your-own-contract) to inventory
   the workspace. Keep unresolved endpoints and assumptions visible.
2. Collect the requirement from its author. Review the domain, failure cases,
   state changes and witnesses before accepting a proposed Lean statement.
3. Use `srbl extract` and [`srbl statements`](../../cli/README.md#plan-and-check-a-requirement)
   to check the implementation and compare elaborated theorem types.
4. Use `srbl prove` for bounded tactic attempts. Review any passing candidate
   before changing project files. Run `srbl verify` on the selected proof.
5. Keep [independent review](../verification/REVIEW.md) outside the session.
   An agent's review text cannot approve the claim or replace a missing proof.

## Frozen local proof attempts

The [repair fixture](../../scripts/compat/repair.py) tries four candidates
against the exact fee statement. The checker reruns extraction, native and
Wasm tests, then checks the Lean candidate and compares the frozen inputs.
Only the proof file may change. The packet can be unsigned for exploration.

```bash
work=$(mktemp -d)
srbl check --manifest examples/fee-split/exact-fee.json \
  --goals examples/verification/fee.goals.json --technical --offline \
  --out "$work/check" --json
SRBL_BIN="$(command -v srbl)" python3 scripts/compat/repair.py \
  --packet "$work/check/review-draft.json" --out "$work/attempts"
```

For another frozen attempt, supply `--signatures`, `--frozen`, a locked
manifest, a template with one indented `srbl_hole` and local `--candidate`
JSON tactic arrays. Keep the existing proof until review.

## Optional providers

`srbl doctor --providers` lists available integrations. Explicit provider
selection can send the selected property outside the machine. Inspect the
payload first and obtain permission. The default call budget is zero.
`--max-calls` allows up to ten requests. A timeout and payload limits apply
per request. Provider billing is external.

After cancellation or failure, repeat the same command with `--resume`.
A call consumes budget before dispatch. Completed stages remain in place.
A changed manifest or provider requires a new directory.
