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
cat > "$work/responses.json" <<'JSON'
[
  {"steps":["rfl"]},
  {"steps":[
    "intro env x y", "unfold_root", "split", "all_simp",
    "constructor", {"witness":{"mul":["y.val","y.val"]}}, "ring", "scalar_tac",
    "constructor", {"witness":{"mul":["x.val","x.val"]}}, "ring", "scalar_tac"
  ]}
]
JSON
srbl run --workspace "$work/market/contract" --spec "$work/spec.json" \
  --mode hybrid --auto-repair --attempts 2 --provider recorded \
  --responses "$work/responses.json" --out "$work/result" --json > "$work/run.json"
srbl replay --evidence "$work/result" --offline --out "$work/replay" --json
```

The recorded provider needs no credentials. The first suggestion tries
reflexivity. The second supplies a distinct witness for each branch.
Inspect the attempt logs in
`result/source/proofs/matched-contract/0/proof-repair/` and the final
status in `result/hybrid.json`. Replay checks saved evidence offline.

## Local helper lemmas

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
