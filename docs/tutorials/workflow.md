# Check a JSON invariant from Rust through Lean

Run this example with the [primed toolchain](quickstart.md), the installed
wheel, Bash, jq and a POSIX host. Use a trusted workspace. Cargo build
scripts and Lean inputs can execute local code. The workflow uses local
tools and caches. It needs no provider account.

From the repository root, try the [complete smoke test](../../scripts/compat/workflow.sh).

```bash
export SRBL_HOME="$PWD"
work=$(mktemp -d)
bash scripts/compat/workflow.sh "$work/cap"
jq '.coverage, .properties[].obligations[].goal' "$work/cap/report.json"
```

The test creates a workspace with the fee example's locked SDK dependencies
and [two Rust methods](../../tests/workflow/lib.rs). It pauses after translation,
resets that stage, resumes and verifies both obligations. A separate
`verify --auto` invocation checks the receipt from scratch. Finally, a [false rule](../../tests/workflow/false-rule.json)
asks for the larger input on a method that returns the smaller one. The
test requires a replayed Lean proof of the negation and checks that the
earlier evidence is marked stale.

## State the invariant

The [input](../../tests/workflow/spec.json) describes the state passed between calls.

```json
{
  "format": "srbl-spec-v1",
  "entrypoints": ["cap-state::*"],
  "infer": false,
  "properties": [{
    "id": "bounded",
    "kind": "invariant",
    "description": "The cap remains at most 100.",
    "locked": true,
    "initializers": ["init"],
    "transitions": {"step": "state"},
    "predicate": {"min": 0, "max": 100}
  }]
}
```

Lean must prove that `init` succeeds and returns at most 100 for any demand.
For `step`, it may assume the input named `state` is at most 100. It must
prove success and the same bound on the result for every limit. The u32
type supplies the lower bound. The report groups these two obligations.
This supports induction over explicit state passed between calls. It
does not establish that a deployed contract stores the result correctly.

Each selected method belongs to exactly one phase and returns the same
integer type. Signed and unsigned 32-, 64- and 128-bit state is supported.
Use `without_env` to list methods that omit Env. The separate
[storage adapter](storage-auto.md) uses a locked manifest and cannot be
combined with `--spec`.

## Start a session on another project

Set `workspace` to a trusted Cargo root. The setup command creates a fresh
starter spec that requests inference for every contract package. Edit
that file before starting the session to specify independent requirements.

```bash
srbl setup --workspace "$workspace" --out "$work/setup" --json
srbl run --workspace "$workspace" --spec "$work/setup/spec.json" \
  --jobs 2 --require-coverage --out "$work/session" --stop-after formalize --json
srbl status "$work/session" --json
srbl continue "$work/session" --attempts 2 --budget 3600 --timeout 1800 --json
srbl report "$work/session" --json
```

The stages are `infer`, `pre-translate`, `translate`, `formalize` and `prove`.
Only the last stage can issue a verdict. It rebuilds from source. An
intermediate successful exit can mean the session paused. Inspect the
status and source path. Time limits are in seconds. Prior failed attempts
count against both the stage budget and attempt limit. Increase those
limits on continue if needed. A completed verdict requires a reset to rerun.

Use `srbl reset "$work/session" --stage infer` followed by `continue` after
editing inputs. Reset retains earlier files and clears the selected stage
and its successors. To rerun proofs alone on unchanged inputs, reset
`prove`. Status and report inspect recorded evidence. They do not check
the current workspace against a completed run.

## Rules and reporting

Selectors accept method or package-qualified shell globs. Every selector
must match. A property's own `entrypoints` narrow the document selection.
Use `--require-coverage` to reject exclusions. A rule can specify an
[operation or Lean proposition](automatic.md) with an id and description.
For example, the following item specifies the minimum of two u32 inputs.

```json
{"id":"minimum","entrypoints":["step"],"description":"Return the smaller input.","operation":"min"}
```

Explicit operations and propositions determine the claim. Without either,
only a small vocabulary of whole sentences is recognized. Unknown prose
stays open. The `locked` flag records intent and defaults to true. Supplied
claims stay fixed regardless of this flag. Setting `infer` to true adds
obligations alongside them. Inspect the actual Lean statement and assumptions.

Compare completed sessions or direct source runs with
`srbl report NEW --previous OLD --json`. The comparison groups obligations
by endpoint and checks the recorded ABI, translated model, goals, assumptions,
dependencies and adapter evidence. A previously checked endpoint with
incomplete current evidence is stale. An unchanged subject can have a
different proof script. Comparison never reuses a proof. Use `--expect`
with the old receipt for an exact fresh verification check.

The Markdown overview and report.json distinguish native and adapter
proofs. Refuted requires a checked witness. Unprovable denotes a translation
blocker. Open includes missing rules and unfinished proofs. Check the
overall exit code for inventory gaps even when individual properties pass.
