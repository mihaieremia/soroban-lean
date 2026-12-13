# Infer accounting relationships

Use the [primed checkout](quickstart.md) and an installed CLI. This example
runs a synthetic two-slot contract with no supplied design or specification.

```bash
export SRBL_HOME="$PWD" CARGO_NET_OFFLINE=true
work=$(mktemp -d)
mkdir -p "$work/contract/src"
sed 's/fee-split-contract/slot-bounds/g' examples/fee-split/contract/Cargo.toml > "$work/contract/Cargo.toml"
sed 's/fee-split-contract/slot-bounds/g' experiments/wasm/fee.lock > "$work/contract/Cargo.lock"
cp tests/workflow/slots.rs "$work/contract/src/lib.rs"
rc=0
srbl repo --workspace "$work/contract" --out "$work/run" --json > "$work/result.json" || rc=$?
test "$rc" = 3
jq '.repository.inferences[] | select(.kind=="accounting") |
    {citation,predicate,assumptions,intent,status,replay,correspondence}' "$work/result.json"
```

Exit 3 is expected here because the source requirements remain open.
The advisory model check can succeed independently. Every inference stays advisory. The source citation,
ABI digest and effect digest bind the observation to the inventory. In this
example the lower bound starts at 10 and can only decrease. The upper bound
starts at 20 and can only increase. The generated claim is
`lower + 10 ≤ upper` on all reachable model states. The checks include
initialization, preservation, enabled initialization and induction.

## Supported shapes

- For two to sixteen initialized unsigned slots, track each update by its
  argument and sign. Try an aggregate equal to two components, a conserved
  sum, then a constant or monotone difference. When a simple equality
  holds for a model with three or more slots, also compute the independent
  affine equalities. If their conjunction passes the model limits, submit it
  as one induction claim. For example, a contract maintaining two totals can
  require both `left + right = mirror` and `mirror = total`. Otherwise the
  report covers only the displayed predicate. Distinct arguments cannot cancel merely because the same
  arithmetic operator appears. Require literal initializers, typed unwrapped
  reads and straight-line updates. Unsupported operations skip this inference.
- For a persistent total and an address map with the same unsigned width,
  recognize initialization, credit, debit and transfer by ordered reads,
  operands and writes. The generated invariant equates the stored total to
  the sum of all balances. See [the fixture](../../tests/workflow/accounting.rs).
- For the [two-account transfer](../../tests/transfer/README.md), require
  the supported ABI and method body. The separate transfer checker uses the
  extracted method with stateful SDK semantics. It checks conservation of
  the pair, framing of other accounts and rollback under the modeled outcomes.

The first two checks require selection of the entire package ABI. The
transfer check applies to a single selected endpoint. The inferred
`stateful` object records the exact input to the model checker. Preserve
`intent = inferred` even after a successful replay. The model assumes live,
faithfully encoded state and atomic failure. The generated induction proof
does not establish Rust, deployed Wasm or production host equivalence.

Run the portable controls and the local Lean induction cases from the root.

```bash
python3 cli/test_protocol_accounting.py
```

## Read the post-state goals

With resolved sources, `srbl repo` also emits per-call drafts for supported
straight-line methods with unit, integer or flat integer tuple results.
The [slot return specification](../../tests/storage-invariants/SLOTS.md#assert-returned-values) can bind a result to pre-state, post-state or an argument. Look under
`.repository.inferences[].predicate.operation` and inspect the associated
source citation, collection, effect positions and assumptions.

| Operation | Requested observation after success |
| --- | --- |
| `storage_frame` | Every unrelated entry retains its previous value or absence. |
| `storage_reconciliation` | For each key, add all matching signed changes to the old balance. |
| `storage_conservation` | The sum over distinct keys stays constant when the symbolic changes cancel. |
| `storage_total_reconciliation` | The change in one scalar total equals the change in the sum of map entries. |

The last proposal requires a unique scalar and persisted map of the same
numeric type and storage class with matching nonzero changes by argument.
It leaves initial equality open. All four proposals are inferred, unlocked
and open. Their presence contributes no proof or user-intent credit.
Unrecognized arithmetic can still support a frame proposal. A local map
mutation alone provides no evidence of a persistent write.

### Check the accounting fixture

From the repository root with an installed matching CLI and primed toolchain,
run the following offline check.

```bash
out=$(mktemp -d)/accounting
bash scripts/compat/accounting.sh "$out"
jq '.theorem_types | keys' "$out/result.json"
```

The [fixture](../../tests/workflow/accounting.rs) uses a persistent total and
an address map. Generated `post_*` theorems quantify over any observed
account. They cover credit, debit and transfer, including unchanged balances
on arithmetic failure. Transfer subtracts the amount when the observer is
the sender and adds it when the observer is the recipient. Both tests can
hold at once. The result then preserves that balance.

`StorageModel.represents_set` relates a successful decoded SDK write to
the abstract accounting map at every key, with missing quantities read as
zero. `StorageModel.transfer_sdk` applies this relation twice. It requires
an ordered initial map, lawful comparison, injective key encoding, correct
decoded amounts, sufficient funds, and a recipient read from the intermediate
map. The two successful writes are premises. To apply this theorem to
another implementation, establish those premises for its actual execution.
The model proof does not establish storage lifetime or Rust and Wasm equivalence.

### Compose calls

The [address-slot check](../../scripts/compat/address-slot.sh) interprets
repeated extracted persistent Address-to-u32 writes with explicit authorization.
`AddressSlot.history_readback` identifies the most recent authorized value
or the initial value. `history_frame` covers untouched keys.
`history_induction` requires a proof of preservation by each successful call.

The [transfer check](../../tests/transfer/README.md) composes the interpreted
extracted transfer over finite histories. Its frame theorem preserves an
arbitrary key outside all requested pairs. Its total theorem requires equal
multiplicity of the two participants in the observed list for each request.
Both history checks remain conditional on their SDK interpretations.

For direct Lean proofs, see the [symbolic key examples](../../tests/host/KeyReasoning.lean)
and [host history examples](../../tests/host/TransactionHistory.lean).
The `srbl_keys` tactic takes read-after-write lemmas and splits key equalities.
The decoded host history runs each request on the previous output ledger.
Failed calls preserve committed state while retaining rollback diagnostics.
The model does not advance time automatically.

The repository report lists **Storage inference coverage** for each selected
endpoint with its ABI outputs, draft count and any extraction diagnostics.
An unsupported method leaves this analysis open even when a separate
theorem checks its return values. Treat persistent state, external balances
and history preservation as separate observations when setting requirements.

## Accounting coverage and CI

Every new repository report contains an `accounting` section. Read it alongside
the verdict for the requested properties. For example, a return assertion
can pass while the relationship between storage and token balances is open.
The section lists accounting requirements and inferred claims, their
endpoints, conditional results and endpoints without storage drafts.
A model check and a draft about the same method are separate claims.
JUnit marks missing coverage and unproved accounting checks as skipped.
For a strict CI check on the saved repository evidence, run

```bash
srbl report "$work/run" --require-accounting --json
```

The check preserves existing run failures. With a successful requirements
run it returns 3 for missing, conditional or open evidence, and 1 for a
reported refutation. Only a nonempty set of proved listed accounting claims
with complete storage coverage can return 0. Inferred drafts remain open
even if a separate source property passes. This conservative gate will
remain incomplete for the current model-only storage backends.
An endpoint without an applicable storage rule is also reported as a gap.

### Helper effects

The inference pass follows the pinned local call graph. It retains a cited
path to each reachable helper storage site. Reachability alone establishes
neither order nor execution. For a complete chain of up to 16 direct
forwarders it also substitutes positional identifiers through typed helper
parameters. This supports a renamed amount argument and a borrowed
environment. The terminal implementation must match the straight-line
storage grammar. Ambiguous callees, recursion, computed arguments and
incomplete graphs leave the substitutions open. The resulting observations
are advisory.

### Check a structured record and external balances

Run the [record vault regression](../../scripts/compat/record-vault.sh)
from a primed checkout.

```bash
work=$(mktemp -d)
CARGO_BUILD_JOBS=4 CARGO_PROFILE_TEST_DEBUG=0 LEAN_NUM_THREADS=3 \
    bash scripts/compat/record-vault.sh "$work/record-vault"
```

The [Lean model](../../SorobanLean/SDK/RecordAccounting.lean) encodes
`amount` and `epoch` using the SDK two-field codec, with signed i128 bounds
and a u32 epoch. The outer map uses decoded runtime keys. Read-after-write
and frame lemmas apply to successful SDK operations on ordered maps.
`history` requires independently observed exact token settlements and
atomic rollback. `mixed_history` proves reconciliation and token conservation
for arbitrary finite histories in an executable exact-settlement model.
It assumes a reconciled initial state, registered assets, no fees or outside
mutations, and a supplied acceptance decision. The model covers deposits,
withdrawals and checkpoints. It does not interpret the separate limit setter.

The [Wasm test](../../tests/workflow/record_vault_wasm.rs) uses two Stellar
asset contracts in the SDK test host with mocked authorization. It checks
stored quantities, epochs, independent token balances and wallet totals after
every sampled call, including rejection. The synthetic fixture exercises a
two-hop configuration setter. The script compares tested and scanned Wasm
bytes and requires offline replay. It expects incomplete source coverage.
Neither the finite test nor the reference model establishes that the
extracted Rust implements the reference model for every input.

### Weighted relationships that reverse during settlement

The numeric fallback can infer a bounded linear relationship even when the
relationship changes direction across calls. For example, suppose initialization
sets `left = 2 * right`, deposits increase left by twice the deposit and right by
the deposit, and settlement replaces the remainder `left - 2 * right` with
`1 - (left - 2 * right)`. The inferred condition is
`2 * right ≤ left ≤ 2 * right + 1`.

The search starts with integer combinations that cancel argument changes.
It substitutes each transition into these expressions until the set closes.
A candidate is discarded if it still depends on an arbitrary argument or
would exceed 64 distinct expressions. The search supports 2 to 16 numeric
slots. It is a fallback after the existing equality and inequality engines.
The guarded slot compiler independently checks initialization, preservation,
and modeled histories. Successful replay gives conditional model evidence.

Run the positive history proof and rejection controls offline with
`python3 -B cli/test_protocol_orbits.py`.
