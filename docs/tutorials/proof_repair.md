# Hybrid proof repair

The source verifier tries its existing templates and deterministic search
before requesting a proof proposal. A proposal supplies steps for a single
frozen theorem. Lean checks the completed proof against the independently
elaborated statement and audits dependencies. The source verifier then
rebuilds the proof in a fresh project. Only a successful replay earns proof
credit. A report of proof success does not establish host correspondence.

## Reproduce a failed attempt and a repair

From a [primed checkout](quickstart.md) with an installed CLI, prepare
the synthetic market contract and select its `cap_order` method. The
requirement asks for the minimum of the two inputs and an existential
witness for the square of the result. All arithmetic in the postcondition
uses natural numbers.

```bash
export SRBL_HOME="$PWD" CARGO_NET_OFFLINE=true
work=$(mktemp -d)
python3 benchmarks/source/corpus/prepare.py "$work/market"
cat > "$work/spec.json" <<'JSON'
{
  "format": "srbl-spec-v1",
  "entrypoints": ["matched-contract::cap_order"],
  "infer": false,
  "properties": [{
    "id": "cap-square",
    "description": "The cap equals the minimum and admits a quadratic witness.",
    "entrypoints": ["matched-contract::cap_order"],
    "locked": true,
    "proposition": "∀ (env : soroban_sdk.env.Env) (x y : Std.U32), {root} env x y ⦃ r => ∃ k : Nat, k + 2 * r.val + 1 = (r.val + 1) * (r.val + 1) ∧ r.val = min x.val y.val ⦄"
  }]
}
JSON
for label in first reuse; do
  srbl run --workspace "$work/market/contract" --spec "$work/spec.json" \
    --mode offline --auto-repair --attempts 2 --knowledge "$work/strategies" \
    --out "$work/$label" --json > "$work/$label.json"
  jq '.obligations[].checks[] | {status, replay, knowledge}' "$work/$label.json"
done
srbl replay --evidence "$work/reuse" --offline --out "$work/replay" --json
```

This example uses no provider. With a fresh index the first run can solve
the existential requirement using the local square lemma. The second run
can select that proof program, check it against the current method and
replay it in a clean project. Inspect `knowledge.rechecked` on a successful
reuse. A strategy match alone never establishes the theorem. Keep the
strategy directory outside the Cargo workspace and any synthetic root.
Compatibility covers the normalized proposition, ABI types, assumptions,
model imports, dependency pins and proof runtime. The strategy directory
is optional and replay of a checked proof uses the saved candidate.

## Diagnose an open proof

After templates, basic search and applicable witness checks fail,
`--auto-repair` enables a bounded sequence of attempts. For each frozen
claim `--attempts N` permits up to `min(4, N)` indexed strategies, up to
`N` local proposals, and up to `N` provider proposals when enabled. The
provider queue separately enforces request and time budgets. The local
search can stop early when it has no distinct proposal left.

The next attempt receives bounded Lean feedback, including the first
visible goal and a diagnostic category. Local edits can remove a redundant
tactic, reverse a failed rewrite or switch arithmetic tactics. Stored
cross-contract steps and their diagnostics are excluded from the provider
packet. The verifier skips duplicate proposals and checks each new body
against the original statement digest. Inspect `proof-repair/attempts.json`
in the endpoint's proof directory for candidate hashes, origins and
diagnostics. The source report records whether clean replay succeeded.

To reproduce a redundant tactic failure followed by a successful local
repair and fresh replay, run from a primed checkout

```bash
PYTHONPATH=cli python3 cli/test_iterative_repair.py OfflineLeanTests.test_adaptive_replay -v
```

## Local helper lemmas

Local repair ranks up to eight candidate programs at a time using the
frozen signature and the last 3,000 characters of Lean diagnostics. It
recognizes natural-number identities for balance conservation, partition
by minimum and maximum, quotient and remainder, quadratic expansion and
existential witnesses for additive gaps and squares. It can split branches,
reduce successful result expressions, decompose conjunctions and try linear
or nonlinear arithmetic. The attempt budget limits how many programs run.

Each named helper introduces a local `have` with a proof and applies it to
each goal. Lean must still prove any side conditions, including sufficient
balance for a debit. The diagnostic text selects a strategy and never
becomes executable code. Run `PYTHONPATH=cli python3 cli/test_tactic_search.py -v`
in a primed checkout to check nine sample statements and replay the
branch-sensitive existential proof without a provider.

The provider returns a JSON object with a `steps` array. The verifier
renders a restricted tactic language. For example, a local helper after
introducing a natural number `x` may look like this.

```json
{"have":"bound","claim":{"le":[0,"x"]},"proof":["omega"]}
```

Use helper relations `eq`, `le` and `lt` and binary expressions `add`,
`sub`, `mul`, `div` and `mod`. Terms may reference identifiers and natural
literals below 2^128. The renderer allows at most 32 steps, four local
lemmas with eight tactics each and expression depth eight. It rejects
arbitrary Lean text, extra declarations and attempts to edit the claim.
Failures supply bounded diagnostic feedback to the next attempt. An
exhausted budget leaves the obligation open.

Run the portable controls and the local helper proof with a fresh replay
by executing `PYTHONPATH=cli python3 cli/test_proof_repair.py -v`.

## Check a false typed requirement offline

When deterministic proof search leaves a typed scalar claim open, the
driver can also test concrete inputs against the extracted method. This
uses no provider. For the ticket fixture, `receivable` clips a negative
amount to zero. The following claim deliberately demands the original
negative value.

```bash
export SRBL_HOME="$PWD" CARGO_NET_OFFLINE=true
work=$(mktemp -d)
python3 benchmarks/source/additional/prepare.py "$work/ticket"
cat > "$work/negative.json" <<'JSON'
{
  "format":"srbl-spec-v1",
  "entrypoints":["ticket-contract::receivable"],
  "infer":false,
  "properties":[{
    "id":"signed-claim",
    "entrypoints":["ticket-contract::receivable"],
    "description":"For a negative input return the same signed value.",
    "locked":true,
    "typed":{
      "requires":[{"lt":[{"arg":"net"},0]}],
      "ensures":[{"eq":[{"result":true},{"arg":"net"}]}]
    }
  }]
}
JSON
code=0
srbl run --workspace "$work/ticket/contract" --spec "$work/negative.json" \
  --mode offline --out "$work/result" --json > "$work/run.json" || code=$?
test "$code" = 1
jq '.obligations[].checks[] | {status, counterexample, replay}' "$work/run.json"
```

Search considers at most 24 input tuples for up to eight scalar arguments.
It includes guard boundaries, small values and type limits when they fit
the sample budget. Lean checks the premises on the concrete arguments,
elaborates the expanded negation independently and checks a single witness
in a fresh replay. The recorded outcome distinguishes a failed postcondition,
unexpected success, unexpected failure and a different failure code.
Exhausting the samples provides no evidence of universal validity.
