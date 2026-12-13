# Check typed storage bindings

A strict run writes a storage report for every ABI endpoint. The report
is under `stateful/0/bindings/report.json` for the
[contract invariant](contract-invariants.md) workflow and
`correspondence/storage.json` in the strict correspondence output.

For a separate SDK 30 exercise with direct persistent, temporary and
instance cells, run this from a primed checkout.

```bash
work=$(mktemp -d)
bash experiments/strict/typed_cells.sh "$work/cells"
jq '.endpoints | to_entries[] | {
  name: .key, status: .value.status, operations: .value.operations,
  helpers: .value.binding.helpers, unresolved: .value.dependency_graph.unresolved,
  assumptions: .value.assumptions}' "$work/cells/proof/report.json"
```

The [fixture](../../experiments/strict/TypedCells.rs) includes address keys,
a custom enum key, a structured position and an ordered map of positions.
Its operations exercise direct `get`, `set`, `has` and `remove`. The generator
also accepts direct address authorization before a write, a zero default on
a u32 read, and forwarding helpers which pass their arguments in order.
The [callback fixture](../../experiments/strict/CellActions.rs) adds typed
forwarding, captured u32 replacement and defaulting through `update`, an
always-successful `try_update` callback, ordinary temporary TTL extension
and limited persistent TTL extension. Read the resulting action statements
under `callback_proof/report.json`. Lean checks the captured callback body,
its `FnOnce` dictionary, the returned and stored values, and ordinary-slot
read preservation after extending a deadline. Arbitrary closure captures
and effects remain unsupported.

Storage closure bodies and indirect trait dispatch stay visible in the
dependency graph even when their behavior remains unresolved.

## What the proof establishes

The checker links the original native dispatcher to the extracted method
using Charon paths, full spans, the method definition and scan artifact
digests. The live Rust file must match both original and selected Charon
source snapshots. The checker uses the selected Aeneas definition verbatim
under a typed storage interpretation. Generated codecs describe the key
and the stored value. For example, a getter returning `Option<Position>`
stores a `Position` and receives the option from the lookup.

Lean checks the transition, read result or successful write effect,
preservation of unrelated slots on a successful mutation, and rollback of
storage and contract TTL on outer failure. For writes requiring authorization,
the frame theorem compares unrelated slots against the state immediately
after authorization. The checker runs a second Lean process against a
separate generated file and compares audited statement hashes. Both
processes use the installed Lean library build.

The [registry example](../../experiments/strict/Fixture.rs) also exercises
two sequential writes and an optional map lookup. Lean proves the two
encoded storage keys select distinct slots. Successful initialization leaves
an empty map and zero total. A failed initialization restores storage even
if the first write succeeded. The lookup agrees with SDK model binary
search on the decoded, ordered map.

To repeat controls against this exact fixture after running
`bash experiments/strict/replay.sh "$work/registry"`, run

```bash
SRBL_STORAGE_SCAN="$work/registry/run/scan/report.json" python3 -B cli/test_storage_binding.py
```

## Assurance boundary

`checked_under_model` is L2 evidence. The SDK conversion dictionaries in the
extracted definition are interpreted using generated codecs. The projection
requires a well-formed collection with every element decodable. Actual SDK
wrappers can delay element conversion. Production SDK execution, host object
identity, guest ABI, charges, compiled code and instance flush behavior still
require separate correspondence evidence.

The dependency graph includes direct static calls and drops, plus potential
trait and closure targets. Potential nodes are candidates. They do not prove
that a particular invocation calls those functions. A successful model
replay never removes an opaque or unresolved edge from this graph.
