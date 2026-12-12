# Draft an attributed rule and replay advisory agents

Use the [installed CLI and primed tools](quickstart.md) in a trusted checkout.
The example runs offline from the repository root. It copies the fee contract,
uses its pinned lock and selects the conservation part of an existing requirement.
It leaves the example, proof and statement lock unchanged.

## Prepare a draft

```bash
set -eu
export CARGO_NET_OFFLINE=true GIT_ALLOW_PROTOCOL=file
work=$(mktemp -d)
mkdir "$work/contract"
cp -R examples/fee-split/contract/{Cargo.toml,src,tests} "$work/contract/"
cp experiments/wasm/fee.lock "$work/contract/Cargo.lock"
srbl scan --workspace "$work/contract" --out "$work/scan" --json > "$work/scan.json"

python3 - "$work/requirements.json" <<'PY'
import json, pathlib, sys
source = pathlib.Path("examples/fee-split/exact-fee.json")
rule, = json.loads(source.read_text())["properties"]
item = {k: rule[k] for k in ("id", "theorem", "statement")}
item.update(endpoint="split", template="financial-conservation",
            source=f"{source}#{rule['id']}")
pathlib.Path(sys.argv[1]).write_text(json.dumps([item], indent=2))
PY

srbl plan --scan "$work/scan/report.json" --requirements "$work/requirements.json" \
  --out "$work/plan" --json
lean --stdin < "$work/plan/TypedDrafts.lean.in"
```

Open `$work/plan/plan.json`. Find the [typed draft](../../schemas/typed-drafts.schema.json)
with `requirement.id` equal to `exact-fee`. Inspect the cited input, ABI,
Rust location, assumptions, result, preservation and success witness. Lean
checks that the abstract propositions are well typed. The conservation rule
alone does not specify which fee to charge. The documented cap requires its
own obligation. Neither draft binds the actual implementation to the model.

## Replay one rule without a provider

```bash
cat > "$work/advice.json" <<'JSON'
{
  "draft": "Confirm the common unit and the two outputs in ABI order.",
  "translation": "Check the extracted split function and unused environment.",
  "formalization": "Add the natural values of net and charge to avoid wrapping.",
  "proof": "Use the checked subtraction rule after proving the charge bound.",
  "review": "The owner must confirm the cap as well as conservation."
}
JSON
srbl assist --manifest examples/fee-split/exact-fee.json --property exact-fee \
  --plan "$work/plan/plan.json" --fixture "$work/advice.json" \
  --out "$work/session" --json
```

Inspect `session.json` and the five `*.prompt.txt` files under `$work/session`.
Each stage gets only the selected rule and its attributed draft. The fixture
supplies text for all stages, makes zero provider calls and leaves review
required. Omit `--fixture` for prompts alone in a fresh directory. The plan
must match the package, rule ID, endpoint, statement and Lean theorem. A
changed plan digest prevents `--resume`. Replaying an old plan does not
check the current source revision. Rescan after changes and obtain
[independent review](../verification/REVIEW.md).

For local analysis, add `--implementation "$work/contract/src/lib.rs"` to
the command above and choose a fresh output directory. With `--plan` the
CLI can include one selected Rust or Lean excerpt of up to 32000 bytes.
The prompts request a trace from inputs through expressions and state
changes to the result, with unknown callees listed separately. The text is
copied into the local prompt files. This option rejects remote providers
and binds resume to the excerpt digest. Excerpts are advisory and can
differ from the extracted code.

## Choose a policy explicitly

Each item in the requirements array supplies `id`, `endpoint`, `source`,
`statement`, `theorem` and `template`. Use the argument names and order below.
All templates require a unique native translation with matching effects.
Ambiguous cases stay open as questions. Unattributed inferences remain
separate and cannot be selected by `assist --plan`.

| Template | ABI and effect evidence | Owner decision |
| --- | --- | --- |
| `storage-persistence` | `(value: u32) → ()`, persistent set | Add a nonempty `key`. Confirm the codec and interval without writes, expiry or upgrades. Check unrelated slots remain unchanged. |
| `authorization-success` | `(author: address, value: u32) → ()`, authorization with optional event publication | Successful calls require the grant for this contract, author and value. Other host checks may fail. |
| `scoped-context` | Same ABI and effects as authorization | Bind the active contract and an observation of successful input history. Check other contracts' histories stay fixed. |
| `financial-conservation` | `(amount: u32, requested_fee: u32) → (u32, u32)`, no opaque calls | Confirm common units, total success and net before charge. |
| `rounded-fee` | `(amount: u32, rate: u32) → (u32, u32)`, no opaque calls | Add `rounding` equal to `floor` or `ceiling` and integer `denominator` from 2 through 4294967295. |

The rounding rule covers rates from zero through the denominator. It divides
the natural product of amount and rate by the denominator, adding denominator
minus one before division for ceiling. At amount and rate one and denominator
10000, the floor witness returns `(1, 0)` and the ceiling witness `(0, 1)`.
With the installed environment active, run `python -I cli/test_intent.py -v`
to elaborate both witnesses and all five policy shapes using synthetic scans.

## Compare two toy update rules

This separate helper takes natural numbers and fixed choices only. It models
one register without overflow or host effects. It accepts no project inputs.
The default initial value is zero. `replace` stores the next value and
`accumulate` adds it to the old value. The `latest` rule uses the initial
value on an empty trace. The `total` rule adds all calls to the initial value.

```bash
set -eu
cases=$(mktemp -d)
python3 scripts/compat/stateful.py --update replace --rule latest --out "$cases/match"
status=0
python3 scripts/compat/stateful.py --update replace --rule total \
  --calls 4 3 --out "$cases/different" || status=$?
test "$status" -eq 1
status=0
python3 scripts/compat/stateful.py --update replace --rule total \
  --calls 7 --out "$cases/one" || status=$?
test "$status" -eq 3
python3 scripts/compat/test_stateful.py -v
```

Each completed case saves `Register.lean`, `lean.log` and `report.json`.
Exit 0 means Lean proved agreement for every natural initial value and
finite trace. Exit 1 means Lean proved the negation using the supplied
trace. Here replacement leaves 3 and the total rule expects 7. Exit 3
means only the observations agreed, as both yield 7 on the single call.
Exit 2 indicates an input or tool error. These verdicts concern only the
[toy model](../../scripts/compat/Register.lean).
