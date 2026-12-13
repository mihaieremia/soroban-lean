# Check a custom Lean property over an extracted method

The [quota contract](../../tests/fixtures/quota/src/lib.rs) caps a request at
a limit. Suppose a second component applies the same cap again. Does it
change the result? The [independent proposition](../../tests/fixtures/quota/formal/Signatures.lean)
states this law directly over two calls to the extracted method.

```lean
def QuotaLaw.stable : Prop :=
  ∀ (env : soroban_sdk_aeneas_shim.Env) (demand limit : Std.U32),
    quota_policy_srbl_audit.Quota.allowed env demand limit ⦃ r =>
      r.val ≤ limit.val ∧ quota_policy_srbl_audit.Quota.allowed env r limit = ok r ⦄
```

For every pair of u32 inputs, the first call succeeds and returns an
allowance within the limit. The second call succeeds and returns the
identical allowance. The generated proof in `derived/candidate.lean`
splits on the extracted branch and solves the resulting inequalities.
This property alone leaves room for an implementation that always returns
zero. A separate [exact minimum rule](consumer.md) can establish how much
the caller receives.

## Run the example

From a [primed checkout](quickstart.md) with the matching wheel installed,
Bash and `jq`, run the [offline driver](../../scripts/compat/formal_spec.sh).

```bash
export SRBL_BIN="$(command -v srbl)"
work=$(mktemp -d)
bash scripts/compat/formal_spec.sh "$work/consumer"
cd "$work/consumer"
jq '{status,sha256,runs}' qualified.json
jq '.claims[0] | {audit,subject,evidence,assumptions}' qualified/first/result.json
```

The driver creates a fresh project, extracts Rust, binds the unused SDK
environment to `Unit`, and registers a property with the same ID, statement
and endpoints as the [goals](../../tests/fixtures/quota/formal/goals.json).
The driver generates the proof locally from the proposition. No provider,
prewritten proof or signed decision is required. It checks three outcomes.

| Run | Expected outcome |
| --- | --- |
| `implicit.json` | Exit 3. The general theorem without an explicit formal binding leaves extracted-source credit open. |
| `stale.json` | Exit 4. A changed theorem name in a copy of the binding fails the comparison. |
| `qualified.json` | Exit 0. Both fresh checks agree on the receipt for the supplied proposition. |

## Generate a proof locally

In the consumer directory, run the following to try the same property again.

```bash
srbl prove --auto --manifest unlocked.json --property quota-stability \
  --inventory extracted/rust-inventory.json --signatures formal/Signatures.lean \
  --out another-proof --json
```

This form uses a final standalone `def Name : Prop := …` in a trusted
signature file. Each covered endpoint needs one public definition in the
extraction inventory. The command unfolds those definitions and tries up
to `--attempts` tactic sequences (default two, maximum five). Subsequent
attempts can use [Lean diagnostics](repair-search.md) to choose tactics.
Lean elaborates the signature independently and compares its type with
the generated theorem. An unsuccessful attempt leaves the rule open.
A successful candidate remains a separate file until the subsequent
extraction and qualification checks.

## Adapt the binding

Start with a [trusted project](../../cli/README.md#bring-your-own-contract)
and its fresh extraction. Supply a manifest, goals requesting
`extracted_source`, a proof and a separate signature file. Use one
`def Name : Prop := …` in the signature file for each corresponding
`theorem Name : … := by …` in the proof. Reference the generated methods
directly in the propositions. Use imported definitions in the signature
and theorem type. Local helpers can appear inside the proof body. For an
invariant, supply a separate initialization proposition and one preservation
proposition per endpoint. Each preservation proposition must reference the
corresponding generated method. The signature and theorem must elaborate
to the same statement, including binder names. Run these commands in the consumer directory above to
regenerate the example binding with new output paths.

```bash
srbl statements --manifest unlocked.json --signatures formal/Signatures.lean \
  --formal-goals formal/goals.json --inventory extracted/rust-inventory.json \
  --out next
jq '.statement_lock="next/theorems.lock.json"' unlocked.json > next.json
srbl qualify --manifest next.json --goals formal/goals.json \
  --signatures formal/Signatures.lean --formal-spec next/formal-spec.json \
  --out next-run --json
```

The generated `formal-spec.json` records SHA-256 digests of the exact goals
and signature files, the theorem names and the selected generated roots.
The statement lock pins the elaborated theorem types. Every check rebuilds
the implementation and checks the links to the original ABI methods.
Ambiguous extraction, unresolved provenance obligations and unverified
adapters can prevent source credit. To run once, use `srbl check --technical`
with the same inputs and a fresh output directory.

The [qualification receipt](qualification.md) concerns the supplied Lean
propositions under recorded assumptions. The checker cannot decide whether
the prose captures the desired behavior or whether every hypothesis is
satisfiable. The example runs Wasm samples and leaves whole-export and
production host correspondence open.

## Recheck the whole Cargo project

From the same example directory, bind the Cargo package to the original
receipt. The pipeline inventories the package and compares the scanned
ABI and Wasm digest with the two fresh proof runs.

```bash
jq -n --arg expected "$(jq -er .sha256 qualified.json)" '{
  format: "srbl-pipeline-v1",
  packages: {
    "quota-policy": {
      manifest: "quota.json",
      goals: "formal/goals.json",
      formal_spec: "candidate/formal-spec.json",
      expect: $expected
    }
  }
}' > plan.json
srbl pipeline --workspace . --plan plan.json --out "$work/pipeline" --json > pipeline.json
jq '{status,coverage,receipt:.packages["quota-policy"].receipt}' pipeline.json
```

Here the single entry point has one registered property. The coverage
count measures which entry points have checked goals. It cannot count
requirements omitted from the specification.
