# Contract-wide accounting invariants

The [supply example](../../examples/verification/supply-conservation.json)
requires the stored total to equal the sum of the balance field of all
accounts. Start with a trusted, locked Cargo workspace and a primed checkout.

```bash
export SRBL_HOME="$PWD"
work=$(mktemp -d)
srbl repo --workspace "$workspace" --spec examples/verification/supply-conservation.json \
  --strict --out "$work/run"
jq '{status, model_status, model_replay, projections, obligations}' \
  "$work/run/stateful/0/proof/invariant.json"
```

**Expect exit code 3 for this conditional model.** The proof report retains
an open contract verdict until the extracted implementation discharges all
the premises. In particular, names in this specification designate required
observations. They do not automatically identify Rust fields or ledger keys.

## What Lean checks

The compiler emits `Invariant.lean` with typed state observations, a predicate
and one endpoint constructor per scanned public method. The wildcard covers
the whole independent ABI inventory. An explicit list must match that inventory
exactly. Both success and failure must be requested.

For the supply pattern, Lean proves that an empty book with zero supply satisfies
the invariant. It proves preservation for arbitrary finite histories of record
replacements with the exact change in supply and rejected edits that leave the
book unchanged. It also checks the following facts about SDK model operations.

- Given a canonically decoded map and a matching state projection, the invariant
  holds exactly when folding over the SDK entries returns the stored supply.
- Given matching projections before and after a successful SDK `Map.set`, a
  previously reconciled supply stays reconciled exactly when its change equals
  the new balance minus the previous balance at that key. Missing keys contribute
  zero. Each update uses the map immediately before that write.
- For a successful SDK `Map.remove`, reconciliation requires a supply decrease
  equal to the removed amount. The removal flag records whether the key existed.

The general induction theorem takes a raw-state decoder, an initial predicate,
a raw step relation, an update relation, frame conditions and cost functions.
Initial states must exist and satisfy the policy. Each endpoint must simulate a
successful update, preserve the policy, roll back the committed projection on
failure and respect the frame and metering equations. Under these assumptions
Lean checks the policy along arbitrary finite histories and sums the charges,
including on failure. Coverage also requires an initialized trace witnessing each
endpoint. Reachability of both outcomes is not assumed.

The report lists each open premise. An extracted storage operation recorded
under `simulation` does not independently establish a complete transition.
A second Lean process checks regenerated proof text. Both processes share
the installed Lean library objects. The report pins the generated source,
elaborated statement types, local theorem dependencies and imported constants.
This is a model replay. SDK and production host correspondence remain open.

## Expression reference

Numbers are mathematical integers. The compiler rejects unknown members,
unbound variables, inconsistent collection shapes, and type mismatches.
A state predicate is required initially and after all steps. Using `old`,
`new` or any call context switches to a transition predicate required for
both successful and failed calls. Unqualified storage in a transition refers
to the resulting state.

| Input | Meaning |
|---|---|
| `{"storage":"total"}` | Numeric storage projection |
| `{"field":{"storage":"position","field":"shares"}}` | Numeric field of a stored record |
| `{"old":"total"}`, `{"new":"total"}` | Prior and resulting numeric storage |
| `{"external":"holdings"}` | Independently observed numeric balance |
| `{"arg":"quantity"}`, `{"ledger_time":true}` | Numeric call argument or ledger time |
| `{"authorized":"owner"}` | Authorization fact supplied by the execution observation |
| `{"outcome":"success"}`, `{"outcome":"failure"}` | Observed call outcome |
| `{"sum":{"collection":"accounts","field":"balance"}}` | Sum over a finite map of records |
| `{"count":{"collection":"prices","kind":"vector"}}` | Number of entries |
| `{"contains":{"collection":"accounts","key":1}}` | Map membership |
| `{"lookup":{"collection":"accounts","key":1,"field":"balance","default":0}}` | Field at the specified key with explicit fallback |
| `{"at":{"collection":"prices","index":0,"field":"price","default":0}}` | Vector field with fallback for a negative or out-of-range index |

Map keys have injective integer projections. Valid maps require unique keys.
Use `"kind":"vector"` for vector sums, counts and quantifiers. Wrap a projection
in `old` or `new` to select the state. Arithmetic supports `add`, `sub`, `mul`.
Comparisons support `eq`, `ne`, `lt`, `le`, `gt`, `ge`. Logical operations
include `and`, `or`, `not`, `implies`. A numeric result requires a success guard.

```json
{
  "implies": [
    {"outcome":"success"},
    {"eq":[{"result":true},{"sub":[{"new":"total"},{"old":"total"}]}]}
  ]
}
```

Use `forall` or `exists` over a finite collection. `key` reads a bound map key,
and `row` reads a bound map or vector field.

```json
{
  "forall": {
    "collection":"accounts",
    "as":"entry",
    "where":{"ge":[{"row":{"var":"entry","field":"balance"}},0]}
  }
}
```

The current projections use numeric fields and one collection level. Other
record shapes need their own typed projection and correspondence evidence.

## Composing a registry initializer and reader

The [registry fixture](../../experiments/strict/Fixture.rs) stores a persistent
address map and a signed 128-bit total under different enum variants. For a
single package with exactly these two operation shapes, SRBL regenerates both
typed storage proofs from the scanned method bodies and compares them with the
storage receipts. It checks that the specified slots match unique enum variants
by exact or snake-case spelling and the record field is an `i128`. The two
methods must use the same schema and book key.

Inspect `storage_composition` in the invariant report. Its model-level proofs
connect the interpreted method bodies to the generated supply predicate.

- `SupplyBinding.writable_initialize` establishes successful initialization
  when both ledger slots have write access. The resulting book reconciles and
  every immediate address lookup returns `none`.
- `SupplyBinding.init_rollback` and `SupplyBinding.read_unchanged` prove that
  failed initialization and any read preserve the decoded projection.
- `SupplyBinding.initialized_history` preserves reconciliation through any
  finite sequence of these operations after a successful initialization.
  `SupplyBinding.history` also applies to an arbitrary already reconciled state.

The decoder requires both entries to be present and successfully decoded.
Missing or unreadable data never becomes an empty account book by default.
These results use a fixed ledger context, canonical map decoding, and an SDK
interpretation of the extracted methods. The general contract obligations,
production charging, host correspondence, and actual Rust conversion
implementations remain open. A different schema or extra endpoint leaves the
specialized composition open and retains the general induction proof.

Run the fixture controls from the same checkout that produced the scan.
The raw extraction and the original workspace must still be available.

```bash
SRBL_STRICT_SCAN="$work/run/scan/report.json" python3 -B cli/test_supply_binding.py
```
