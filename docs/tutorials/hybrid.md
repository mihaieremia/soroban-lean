# Verify a workspace with mixed requirements

Use an [installed wheel and primed checkout](quickstart.md) and a trusted
Cargo workspace with a lockfile. Compiling a workspace runs project code.
The default `srbl run` workflow remains available. Adding `--mode` selects
the combined requirement workflow.

## First run without a provider account

From the checkout run the recorded example.

```bash
export SRBL_HOME="$PWD"
work=$(mktemp -d)
bash scripts/compat/hybrid.sh "$work/example"
cat "$work/example/check/report.md"
```

The example binds three independent requirements to the same entrypoint.
One comes from locked JSON. The design text supplies one recognized
requirement and one unfamiliar wording. Only the unfamiliar line uses the
recorded proposal and review. The first draft refers to an unknown ABI input.
The second compiles and a separate reviewer checks it against the citation.
Lean checks all three statements independently. Recorded responses exercise
the integration without measuring a live model.

### Repair an invalid draft

Use `--attempts 2` for one initial request and one possible retry. Each
attempt counts against the same global time and request limits. For a
repairable rejection, the next request includes the original packet with a
[structured diagnostic](typed_rule.md#diagnose-a-rejected-draft). It omits
the rejected reply and raw compiler messages. The event keeps the logical
`request_sha256` for budgeting and records the revised `dispatch_sha256`.
Continuation preserves prior attempts and the latest diagnostic. Offline
replay revalidates the cached answer without calling a provider.

A cited rule with an existing predicate cannot be redrafted. A deterministic
conflict, explicit abstention or unavailable interpretation leaves the
requirement open. The checker screens explicit total-input clauses for
extra preconditions. For example, a subtraction guarded by the correct
operand order is allowed, but an unrestricted subtraction can underflow.
This screening handles a limited arithmetic grammar. It cannot establish
complete agreement with arbitrary prose.

The reviewer sees the original requirement, ABI and compiled claim. It
receives no author feedback. A dissenting judgment stays open and does
not trigger another attempt. Repaired source discoveries retain inferred
status and do not establish user intent.

| Mode | Drafting and review |
|---|---|
| `offline` | Use supplied JSON, the design grammar, ABI and source patterns. Leave unsupported clauses open. |
| `hybrid` | Add provider drafts for unresolved clauses and eligible uncovered methods. Review each AI interpretation of an independent requirement. |
| `assisted` | Delegate more description-only JSON rules by skipping the extended design grammar for them. The basic grammar, ABI checks and proof engine still apply. |

A code-derived claim stays labeled inferred. A proof of such a claim cannot
confirm business intent. Independent review sees the cited requirement, ABI
and compiled claim without the proposal conversation. Use
`--independent-judge` to require matched reviews for every claim. A
disagreement, missing review or unsupported scope prevents overall success.
The reviewer may use the same underlying model in a new conversation.
Its judgment is advisory evidence of intent, separate from the Lean proof.

## Supply requirements

```bash
srbl run --workspace "$workspace" --mode offline --spec "$spec" \
  --design "$design" --require-coverage --jobs 4 --out "$work/local" --json
srbl status "$work/local" --json
srbl report "$work/local" --json
```

Both requirement files are optional. The JSON selection bounds the run.
Use [typed predicates](typed_rule.md) for explicit arithmetic, quantification
over supported collection models or failure claims. Unknown clauses stay
in the denominator. The [build recovery](build_repair.md) and
[proof repair](proof_repair.md) paths are enabled with `--auto-repair`.
The driver may reuse an earlier proof as a candidate, but it extracts and
checks the current subject again.

## Use an approved isolated synthetic fixture

For production repositories use [authorized repository mode](provider_authorization.md).
Live `srbl run` requires an explicit provider and synthetic root. Only run this
example when the fixture and its specifications may be sent to Claude Code.
The root is a caller declaration of scope. Use a separate directory containing
only the intended fixture. The CLI checks input paths and uses a subscription
session. It refuses credential overrides. It never falls back to another
provider. The live path can send requirement text, ABI and claim data, method
tokens, translated method definitions and bounded proof diagnostics.
Use offline or recorded mode for material that must stay local.

```bash
srbl run --mode hybrid --provider claude --synthetic-root "$fixture" \
  --workspace "$fixture/contract" --spec "$fixture/spec.json" \
  --auto-repair --independent-judge --attempts 2 --max-requests 20 \
  --timeout 120 --budget 600 --jobs 3 --out "$work/live" --json
```

Timeout and budget bound individual and cumulative provider seconds.
Local extraction and Lean have separate time limits. `--provider-max-usd`
caps the provider's usage estimate where available. It does not authorize
API billing. The local queue contains draft bodies. Keep it private.

## Resume or replay

```bash
srbl continue "$work/interrupted" --attempts 3 --json
srbl replay --evidence "$work/live" --offline --jobs 3 --out "$work/replay" --json
srbl run --mode offline --workspace "$workspace" --spec "$spec" --design "$design" \
  --previous "$work/local" --out "$work/edited" --json
srbl report "$work/edited" --previous "$work/local" --json
```

Continue an interrupted or incomplete run with unchanged inputs. A restart
retains previous attempts and provider usage. It can contact the same
provider again. Replay always uses the local queue and a fresh proof
directory. It requires the original workspace, specification files, primed
toolchain and trusted evidence directory. `--previous` supports changed
inputs. The candidate key includes the elaborated statement, extracted
definitions, supplied predicate, imported models and Cargo lock.
A matching key still requires a new Lean check and clean replay.

Inspect `report.md` and `hybrid.json` for scope, intent and proof verdicts,
then `source/source.json` for assumptions, translation evidence and paths
to individual statements. Exit 0 means the selected requirements passed.
Exit 1 includes a refutation, 2 reports operational failure, 3 signals
incomplete evidence and 4 indicates changed inputs or replay mismatch.
A matching replay preserves the original verdict, including exit 1.

## Stateful evidence

For the supported [two-account transfer](../../tests/transfer/README.md)
use the dedicated checker after preparing the fixture. The checker requires
the primed library checkout and its host bridge template.

```bash
srbl transfer --library "$SRBL_HOME" --workspace "$fixture/transfer-contract" \
  --out "$work/transfer" --json
```

The generated proof binds the selected method to the model. The bridge
also checks the success result and committed balances against a decoded
ledger frame with the stated access and hook assumptions. Run the separate
Wasm fixture for finite SDK observations. A successful transfer check leaves
production host and binary correspondence open.

### Combine model and source checks in one run

Use `srbl run --mode offline --spec` with a
[slot invariant](../../tests/storage-invariants/slots.json) or
[accounting invariant](../../tests/storage-invariants/shares.json) for a
single contract. A workspace can instead use the following wrapper. Save it
as `transfer.json` for the transfer example above.

```json
{
  "format": "srbl-hybrid-spec-v1",
  "stateful": [
    {
      "id": "transfer-balances",
      "kind": "transfer",
      "package": "transfer-contract",
      "endpoint": "transfer"
    }
  ]
}
```

```bash
srbl run --workspace "$fixture/transfer-contract" --mode offline \
  --spec transfer.json --out "$work/balances" --json
srbl replay --evidence "$work/balances" --out "$work/balances-repeat" --offline --json
```

For storage, use `"kind": "storage"` with a matching ID, package and a
`specification` object containing the complete storage invariant in place
of `endpoint`. Add an optional top-level `source` object containing a
complete `srbl-spec-v1` document for other claims. All checks use the same
fresh inventory. The report preserves `checked_under_model` and
`refuted_under_model` separately from source proofs. Coverage is computed
across selected endpoints and model bindings. The transfer example leaves
its constructor out of scope. Use `--require-coverage` to reject omissions.
The current independent AI reviewer handles individual source rules.
Requiring that reviewer on model-only claims leaves overall intent open.
