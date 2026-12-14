# Reusable SDK and storage proofs

The acceptance command is `srbl repo --workspace ./contract --spec invariants.json --strict`. Its status is incomplete whenever a required dependency is unresolved. A theorem about a model is useful on its own. Applying it to a deployed contract requires a separate proof that the implementation satisfies that model.

## First integrated case

Use a synthetic registry with a typed key, a map of structured records and a separate supply cell. Verify initialization, read, replace and remove, including repeated keys, malformed values, overflow and failure after the first write. Freeze the expected result, changed and unchanged cells, external effects and failure state before proof search. Independently derive the total from decoded rows and reconcile that total with the supply cell. Prove preservation by induction on arbitrary finite request lists. Include a successful state-changing witness.

The [strict fixture](../../experiments/strict/Fixture.rs) currently exercises initialization and read. [SupplyLedger](../../SorobanLean/SDK/SupplyLedger.lean) separately proves laws for mixed histories under model assumptions. The next integration step is to translate a concrete update method, instantiate those laws with its extracted edits and close both the success and failure simulation obligations.

## Work and acceptance gates

| Order | Work | Evidence required to close |
| --- | --- | --- |
| 0 | Inventory | Every pinned SDK declaration and host import has a target, configuration, implementation identity, dependency graph and disposition. Reconcile all differences with the compiler output. |
| 1 | Conversions | Prove representation, round trip, key injectivity and exact rejection for each supported primitive and recursively composed type. Include object-backed values and malformed inputs. |
| 2 | Derives and traits | Match macro expansion and the selected conversion dictionary to extracted bodies. Prove each generated codec agrees with those bodies in both directions. |
| 3 | Collections | Prove comparison, ordering, replacement, iteration, missing entries, bounds and errors for maps, vectors and bytes. Transport the laws through object handles. |
| 4 | Structured storage | Compose the codecs with all three storage classes, read, write, update, removal, TTL, restoration and failure. Prove the frame for every untouched cell. |
| 5 | Helpers | Resolve each call transitively through modules, generics, closures and generated methods. Bind every return path and ordered effect to the extracted method. |
| 6 | Host | Check dispatch, ABI, state relation, borrowing, budget, errors, traps and rollback for every admissible input and corresponding initial state per import. |
| 7 | Transactions | Compose call frames, authorization, external token state, events and rollback. Prove preservation through successful and failed calls over arbitrary histories. |
| 8 | Invariants | Compile reviewed typed properties to frozen Lean statements with initialization, step, frame, failure and non-vacuity obligations for every public entry point. |
| 9 | Reuse | Key checked statements by source, compiler, features, target, toolchain, assumptions and transitive proof dependencies. Invalidate dependents on changes and recheck each instantiation. |
| 10 | Qualification | Rebuild offline in a clean directory, audit axioms and compare all pins. Require negative controls for changed bodies, claims, assumptions, dependencies and omitted endpoints. |

Run inventory and extraction alongside library proofs. Advance one complete dependency chain through gates 1–5 before extending the generator to more shapes. Run host refinement in parallel, beginning with a ledger getter and then shared conversion, collection and storage dependencies. Extend by family only after one full import certificate passes independent replay.

## Interpreting progress

The [semantic inventory](SEMANTIC_INVENTORY.md) identifies candidate implementations. Matching a location or observing a Wasm import does not discharge correspondence. The [setter extraction](../../experiments/sdk-storage-extraction/README.md) checks native dispatch under conversion and host assumptions. Track these assumptions independently of the [storage model tests](../../tests/host/SupplyLedger.lean).

Report distinct counts for discovered declarations, extracted bodies, checked model laws, conditional refinements and complete production import certificates. The production baseline is 0 of 200 universal import certificates. Count an endpoint only after its entire required chain replays. Preserve the previous result on a replay mismatch and report the changed evidence.

## Replaying conditional SDK components

Use a primed checkout with the pinned Rust dependencies, Aeneas bridge and
`AENEAS_HOME` set. Give the runner a fresh directory.

```bash
python3 -B experiments/strict/test_components.py
python3 -B experiments/strict/components.py .srbl/sdk-component-review
```

The runner uses a shared Cargo dependency cache. It repeats extraction, Lean
checking and mutation controls in separate directories. It writes
`index.json` only after both reports for each family are byte-identical,
the source and theorem pins agree with the checkout, and shared source
files agree across families. The index is a local summary of those runs.
Rebuild it before relying on its contents. It does not import proof terms
into an endpoint theorem or authorize a strict pass.

| Checked component | Distinct statements | Remaining boundary |
| --- | ---: | --- |
| [Primitive traits](../../experiments/sdk-val-extraction/README.md) | 36 | Native Rust, selected primitives and optional values. General user-defined types still need concrete dictionary proofs. |
| [Address conversion](../../experiments/sdk-address-extraction/README.md) | 12 | Wasm-target Rust and modeled guest handles. Production object admission and compiled execution remain open. |
| [Map access](../../experiments/sdk-map-extraction/README.md) | 16 | Both Rust targets check the same statements. The Wasm target assumes one unwrap helper. Host callbacks and compiled Wasm remain open. |
| [Storage setters](../../experiments/sdk-storage-extraction/README.md) | 10 | Native Rust dispatch for all three classes assumes conversion dictionaries and the host write callback. |

The [object lookup projection](../../experiments/handle-extraction/lookup/README.md)
and [ledger comparator](../../experiments/universal/ledger_compare/README.md)
have separate host replay instructions. Their projections and cost inputs
do not establish full state and budget transitions.

## Installed integration checks

After [building and installing the wheel](QUALIFICATION.md), use a fresh SDK
inventory and the fixture scan from [strict verification](../tutorials/strict.md).
Set `CONSUMER` to the installed virtual environment's Python executable.
The native SDK inventory requires the pinned nightly toolchain and primed
Cargo dependencies. Keep its generated lockfile for the next run.

```bash
export SRBL_HOME="$PWD" SRBL_MACRO_E2E=1 CARGO_NET_OFFLINE=true
export SRBL_STORAGE_SCAN="$PWD/.srbl/strict-example/run/scan/report.json"
export SRBL_STRICT_SCAN="$SRBL_STORAGE_SCAN"
export SRBL_SDK_INVENTORY="$PWD/.srbl/native-inventory"
python3 -B scripts/compat/sdk_inventory.py --out "$SRBL_SDK_INVENTORY"
sdk_manifest=$(cargo metadata --offline --locked --format-version 1 \
  --manifest-path "$SRBL_SDK_INVENTORY/Cargo.toml" |
  jq -er '[.packages[] | select(.name == "soroban-sdk" and .version == "30.0.0")] |
    select(length == 1) | .[0].manifest_path')
export SRBL_SDK_ROOT="$(dirname "$sdk_manifest")"
"$CONSUMER" -I scripts/compat/installed.py
```

For a repeat run, pass `--lock /path/to/previous/Cargo.lock` to the inventory
command and supply a new output directory. Older inventories without a
manifest digest must be regenerated. The suite expects the authenticated
provider test to be skipped and all local checks to run.

## Generated guest-frame laws

[FieldFrame](../../SorobanLean/SDK/FieldFrame.lean) connects generated codecs
to the guest model. Each codec gets a theorem for reading a successful export
after the tables grow and one for preserving an admission error. Each named
record also gets proofs for reading its ordered field buffer, decoding a
sparse scan over sorted entries, and allocating an optional record. In the
last theorem, None uses no slot. Some requires both table lengths below 2^31.
These statements concern the representation policy of `GuestAbi.encode`.
The host may use a different policy for an equivalent value.

To inspect the registry fixture, select the theorem names in the package
codec report. The output codec is associated with `read::output:0`.

```bash
jq '.abi_codecs, (.statements | keys[] | select(test("words_|word_|optional_capacity")))' \
  "$RUN/correspondence/0/codecs/report.json"
```

A checked field buffer assumes successful export of its words. The scan
law requires ordered input and preserves the exact decoded result, including
errors. Guest memory access, macro-generated Rust, production host state
and charges require additional evidence.

Run `python3 -B experiments/strict/field_control.py` to check that Lean rejects a capacity claim that drops the None case.

## Extracted record conversion checks

The [registry extraction](../../experiments/sdk-record-extraction/README.md)
checks generated Rust conversion bodies for the strict fixture in a separate
experiment. Its encoder and decoder theorems connect the field order and
guest words to the generated Position codec. The conditional read theorem
follows the raw dispatcher through the storage and map calls and checks the
optional ABI result. Extracted Rust and SDK adapters determine the Option
branch and choose between the Position encoder and the Void conversion. Generic get and set laws
now reduce extracted SDK operations to raw host call outcomes. The registry
read specializes these laws to persistent storage and follows the extracted
map lookup. A durability mutation must fail the original claims.
The SDK callback assumptions
and descriptor transformation still require justification. Keep these
results separate from the strict CLI's endpoint and host coverage.

The [initializer projection](../../experiments/sdk-record-extraction/StateProof.lean)
uses the generated enum and record codecs with two persistent cells. Lean
checks slot separation, readback of an empty Accounts map and zero supply,
and restoration of storage and contract TTLs on either write failure.
The [two-write laws](../../SorobanLean/SDK/OrderedWrites.lean) also frame
reads at unrelated slots. The bridge assumes successful setup, guest word
admission, and agreement between each raw callback and the decoded ledger
at that program point. The [initializer extractor](../../cli/srbl_core/storage_transition.py)
now generates these cells and the ordered writes from structured LLBC.
The registry replay checks both generated artifacts and the original
refinement claims. The [helper fixture](../../experiments/strict/HelperRegistry.rs)
routes the same writes through a re-export, nested functions and a private
associated method. The extractor binds shared references, propagates
returned values and records each write's call path. The
[focused check](../../experiments/strict/check_helpers.py) compares the
generated action with the direct initializer's frozen hash.
Two nested generic helpers are instantiated separately for an address map
and an i128. The checker validates forwarded IntoVal clauses against the
SDK blanket implementation and rejects missing or mismatched bindings.
Const generics, other trait bounds, recursive helpers, mutable references,
general branches, production host
agreement, budget and compiled execution remain open.

## Strict storage projection

`srbl repo --strict` reports a `transition` disposition on every endpoint.
The [transition checker](../../cli/srbl_core/transition_report.py) uses a
private copy of the pinned Rust sources and lockfile, validates the library
manifest change with Python 3.11 or later, and runs Charon for
`wasm32v1-none` as an rlib. This avoids treating native cleanup code as
Wasm behavior. Source bytes and line ranges must match the endpoint index.
The [dispatcher check](../../cli/srbl_core/transition_dispatch.py) follows
the unique Rust export through its raw wrapper, checks the argument order
and the selected method declaration, and traces the returned value into
the SDK result conversion. The receipt records the compiler IDs and value
flow. It does not prove conversion semantics or equivalence to linked Wasm.
Projects requiring additional generated files or unsupported manifest
layouts may remain open.

| Disposition | Evidence |
|---|---|
| `open` | No supported transition. The diagnostic records the reason. |
| `projected` | A storage operation and Lean cells were generated. Proof replay is incomplete. |
| `checked_under_model` | Two isolated Lean builds agreed on the generated model claims and their dependencies. |

The [read extractor](../../cli/srbl_core/map_read_transition.py) recognizes
a persistent map read with an address argument and an optional record result.
It checks both branches of the Option propagation, including the early return
on absent storage, and traces the address into the final map lookup.
A local helper may return the optional stored map or perform the lookup.
The extractor checks argument and return types at each helper boundary and
records the declaration path for each SDK call. The helper fixture splits
the flow across a wrapper, a loader and an associated lookup method.
General branching and callbacks on the missing-value path remain open. The
generated model admits the outer map, searches its ordered raw entries
and decodes only the requested value. The [read laws](../../SorobanLean/SDK/LazyMapRead.lean)
connect canonical typed reads to that outer representation. The generated
claims cover storage failure, absent storage, a missing address, successful
or invalid selected records, canonical lookup and typed write readback.
Other records need no decode hypothesis. A selected conversion panic is
an inner model error, separate from outer host errors. Exact production
trap propagation and resource charging remain open.

The [chain generator](../../cli/srbl_core/transition_chain.py) pairs a read
with each compatible write sequence in the same extraction. It selects
the last write to the persistent key and checks that it stores an empty map
with the same record type. After commit, every owner lookup returns None.
After failure, the entire lookup result agrees with the pre-call result.
Both statements use the same ledger context. TTL advancement, intervening
transactions and production dispatch are outside these laws. Each producer
is recorded in order in the read receipt's `chains` list.

For writes the checker derives storage and TTL rollback and final readbacks.
The [sequence laws](../../SorobanLean/SDK/WriteSequence.lean) decompose a
successful commit into individual steps. The generator selects the last
write to each key within its storage class and proves that later writes
preserve that slot. It leaves equality between different key codecs open.
The [five-write fixture](../../experiments/strict/SequenceRegistry.rs)
overwrites both persistent keys and stores a separate temporary value.
Instance writes describe the frame view before host persistence. For two writes it
also checks the second failure and successful typed readbacks, requiring
different slots to retain the first value. The proof assumes decoded
storage operations. No disposition closes the source, SDK, production host
or linked Wasm obligations. The package's `transitions` directory under
`correspondence` contains the compiler output and build metadata. Each
projected endpoint has a trace, generated Lean and separate proof evidence.
Run `SRBL_TRANSITION_RUN="$out/run" python3 -B cli/test_transition_report.py`
against the strict registry fixture to check source and receipt drift.

### Mixed storage qualification

Use a fresh output directory for the [sequence check](../../experiments/strict/check_sequence.py).

```bash
python3 -B experiments/strict/check_sequence.py .srbl/sequence-check
python3 -B experiments/strict/check_sequence.py .srbl/sequence-check --inspect
```

This focused check builds Wasm, discovers both exported functions, resolves
their signatures and locations through the Rust module graph, and derives
the codec schema. Inspection reads the Wasm ABI again using Stellar CLI. It calls
the strict transition generator and replays its model proofs in isolated
Lean builds. Inspection verifies the ordered trace and requires readback
of the second persistent Accounts write, the temporary Accounts value and
the final persistent TotalSupply value. The earlier writes have been
overwritten. It checks all nineteen transition theorem names, the generated
proof sources, and the saved dependency evidence. It does not run macro capture or the entire repository verification command.

For the supported address-to-optional-record read, the generator checks the
ABI signature and uses both generated slot codecs. `abi_return` relates the
returned guest word to the decoded owner and exact ledger lookup. Decoding
remains stable under frame extension. `abi_after_set` proves readback after
a successful typed write, given a decoded argument and room to export a
present record. An absent value needs no object slot. `abi_invalid` maps
malformed selected records to a modeled conversion panic. The supplied
frame abstracts intermediate host allocations. Production dispatch, traps,
budget charges and linked Wasm correspondence remain open.

For each compatible initializer, `return_commit` proves that reading the
committed empty map returns the exact Void word and leaves the supplied
frame unchanged. `return_failure` proves equality of the entire modeled
read outcome before and after a failed transaction, including errors, for
every argument word and the same starting frame.

The separate edit laws take a successful typed initial read and a successful
`StoredMap.commit`. For arbitrary ordered batches, `read_after_edits` gives
the queried key's final value. For two edits on one key, `abi_repeated_key`
returns a word decoding to `second (first previous)` given a valid argument
and export capacity. A replacement can ignore its incoming value. These
laws do not assert that any Rust writer implements the supplied edits.

### Populating a fresh map from endpoint arguments

Run `python3 experiments/strict/check_sequence.py --replace /tmp/srbl-replace`
with a new output directory. Use `--inspect` on that directory to check the
saved evidence. The fixture takes two address/record pairs, constructs a
fresh map and saves it to persistent storage. The compiler projection
tracks the argument indices through moves and mutable receiver borrows
and checks that the saved map is the populated one.

`StoredMap.populate_sound` proves that successful SDK model insertions
implement ordered replacement. For the fixture, querying the second
address yields the second record even if the addresses coincide. Any
different first address retains the first record. The chained theorem
uses those ordered updates to specify the decoded guest result at every
address. It assumes decoded writer arguments, successful map population
and ledger save, a valid read argument and sufficient export capacity.
Failed saves preserve the previous map read. Extraction of this writer
shape currently requires direct calls on one fresh map with one persistent
save. Conversion implementations, compiler refinement and production
host execution remain separate obligations.

### Updating a loaded map

Use `python3 experiments/strict/check_sequence.py --update /tmp/srbl-update`
to compile the loaded-map fixture and independently replay its proofs.
The supported Rust flow is a persistent `get`, an `Option::unwrap`, one
or more direct `set` calls on that map and a persistent save to the same
key. The loader distinguishes failed reads, absent maps and failed map
mutations. The missing-map case models unwrap failure before the save.

Typed readback assumes a canonical initial map and successful
preparation and save. The `untouched` theorem preserves every prior lookup
outside the written keys. The chained guest result starts with the prior
lookup function and applies each assignment in compiler order. The raw alternative
`raw_post` assumes an ordered initial map and successful preparation and
save. It preserves every untouched raw lookup and computes the selected
record outcome by folding assignments over the prior lookup, including
any conversion error. `after_raw_write` carries that result through the
guest reader for arbitrary input words. An assignment can replace a
malformed record without decoding it. Production panic lowering, metering
and correspondence with executable Rust remain open.

Use `--helpers` in place of `--update` for the nested writer fixture.
SRBL resolves local structured helper bodies and tracks the same map
through mutable reborrows and shared borrows for saving. The trace records
the caller declarations and both invocations of the same leaf helper.
The supported shape has one map. Opaque bodies, recursive calls, multiple
mutable map arguments and escaping map references keep the projection open.
The model still relies on the compiler's borrow checking.

### Writer guest words and chained return

The generated `invokeWrite` admits each input word using its ABI slot's
codec in declaration order. `reject_input_i` requires successful admission
only for earlier arguments and identifies the failing slot and error.
`abi_commit` relates the exact Void result and final state to successful
map preparation and transaction commit. `abi_post` derives the stored map
and decoded unit result from that successful invocation. Separate laws
cover preparation failure and rollback on a failed save.

For compatible readers, `after_guest_write` connects the admitted writer
words to the subsequent read result under the supplied read frame and
export capacity. The writer uses a supplied frame throughout, with no
intermediate allocation or budget model. The two guest frames can differ.
These statements describe the decoded projection. Compiled wrapper execution
and production SDK conversion correspondence remain open. Earlier writer
receipts need regeneration because the checked claim inventory has changed.

For address and map-backed record arguments, `abi_export` constructs
the entire guest word sequence from typed values under the model's boxing
policy. Each argument appends one object and one relative handle. Both
tables may reach exactly 2³¹ entries. If either would exceed that limit,
`abi_export_full` proves that the modeled export returns
`unsupportedValue`. Previously exported arguments still select the same
typed updates after any extension of both tables that preserves their
prefixes. The proof covers allocation during argument export and tolerates
later allocations. It does not establish which allocations the production
host performs or what they cost.

### Ordered assignment accounting

[MapAccounting](../../SorobanLean/SDK/MapAccounting.lean) proves that a
successful batch changes the map's finite sum by the independently
computed `netChange`. The reference reads each old amount from a lookup
function and updates that function after each assignment. A repeated key
therefore subtracts the immediately preceding amount. This library lemma
is parameterized by a raw-value measure. It does not choose a balance field
or establish correspondence with an external supply cell.

[TypedMapAccounting](../../SorobanLean/SDK/TypedMapAccounting.lean) proves
that successful assignments preserve canonical encoding. For supported
map writers, SRBL emits a `sum_<field>` claim for each direct signed or
unsigned 32-, 64-, 128- or 256-bit integer field. Signed fields use signed
interpretation, unsigned fields use natural numbers, and totals use
mathematical integers. The writer must return Void successfully. Loaded
writers require an initially canonical map. Fresh writers start at zero,
so their delta describes construction from empty, even when replacing a
previous storage cell. Each theorem derives the final typed rows from
the stored result and checks the field sum against the ordered assignments.

The equality with an independently supplied total is conditional. If the
prior total matches the initial field sum, agreement after the write holds
exactly when the external change equals the computed delta. This does not
prove that any endpoint reads or updates an external total. Numeric field
coverage includes timestamps and does not infer economic intent.

### Reconciling an independently stored integer

Run `python3 experiments/strict/check_sequence.py --accounting /tmp/srbl-accounting`
with a new directory. The synthetic registry initializes a persistent
Accounts map and a separate i128 TotalSupply cell, then exposes a nested
map writer and a reader. SRBL links the map writer to compatible
initializers and uses the last persistent write to each key. Temporary
writes and overwritten integer cells are excluded.

The generated initializer theorem reads both cells after commit. A second
theorem proves the map write leaves the integer cell unchanged using
distinct encoded keys. For each direct numeric record field, the
reconciliation theorem assumes a canonical starting map, an initially
matching stored integer and a successful guest write. The resulting
integer read agrees with the resulting field sum exactly when the
independently computed net change is zero.

This is a preservation criterion. It leaves the zero-change obligation
open for arbitrary assignments. A comparison with TotalSupply does not
identify a field as the protocol balance or establish an external token
balance. The model covers a single map save, with no simultaneous integer
write in the update method.

### Scope of the five parallel extensions

1. **Rust control flow.** The writer projector enumerates up to six Boolean
   ABI flags across nested helpers, checks both switch arms and generates
   conditional assignment lists. The selected storage key and durability
   must agree across paths. [LoopExecution](../../SorobanLean/SDK/LoopExecution.lean)
   covers finite loops, early exits and rollback given a step model. General
   compiler lifting of loops, closures, computed guards and trait dispatch
   remains open.
2. **Recursive codecs.** Plain local generic aliases expand before comparing
   type declarations. Conditional derive evidence now depends on child
   conversions. [NestedCodecs](../../SorobanLean/SDK/NestedCodecs.lean)
   composes list, map, optional row and record buffer laws from leaf
   correspondence. Bounded, const, lifetime and cyclic aliases remain open.
3. **Storage.** Direct Env-only get, has and remove operations on unit
   enum keys have projections for all three classes. Instance changes are
   tentative before flush. [TypedTtlSequence](../../SorobanLean/SDK/TypedTtlSequence.lean)
   covers repeated TTL extensions and rollback in the restored data model.
   Extracting arbitrary TTL sequences and instance flush remains open.
4. **Histories.** A compatible loaded writer and reader produce
   `WriterHistory.history_sound`. A finite script may choose its next request
   from the previous outcome. Reads include guest results, preparation can
   reject updates and a failed save restores the map. The history starts
   from a present ordered map in a fixed context. The separate
   [EndpointHistory](../../SorobanLean/SDK/EndpointHistory.lean) library
   handles typed child-call continuations and recovery given dispatch and
   step proofs. Generated scripts do not automatically resolve external
   callees or arbitrary endpoint bodies.
5. **Invariants.** With a scan, the invariant compiler emits per-endpoint
   success, failure-site and coverage obligations. Input and storage
   sites bind to ABI and operation fingerprints. Unresolved and residual
   cases remain mandatory. The conditional induction proof needs faithful
   path bindings and exhaustive coverage. Inspection checks the visible
   obligations against the saved invariant, source and both Lean logs.

Run `python3 experiments/strict/check_projections.py /tmp/srbl-projections`
to build and replay the Boolean, direct storage and TTL endpoints. The
optional `--branch`, `--operations` and `--ttl` directories reuse saved Rust and
Wasm captures. Run `python3 experiments/strict/check_sequence.py --accounting /tmp/srbl-ledger`
for initialization, ledger comparison and adaptive histories. Use new
output directories for each run. None of these checks establishes
production host equivalence or Rust-to-Wasm refinement.

### Direct TTL calls

Run `python3 experiments/strict/check_projections.py /tmp/srbl-ttl --only ttl`
for the five SDK 30 fixture endpoints. SRBL follows u32 endpoint arguments
through compiler copies into threshold and target positions, or target,
minimum and maximum extension positions. The temporary example reverses
the ABI argument order. Persistent storage supports both variants, temporary
storage supports threshold extension and instance requests target both
the current instance and its code.

The generated statements check input rejection in order, the exact
restored-ledger transition, the resulting data or instance deadline, the
successful Void result and rollback with the modeled error. The instance
deadline statement covers the instance entry. The code update is included
in the underlying joint request. The direct projection requires an Env,
u32 arguments, a unit return and a single SDK extension call. Keyed requests
require a local unit enum key. Computed parameters, multiple operations,
production metering and compiled execution remain open.

### Write followed by data TTL renewals

Run `python3 -B experiments/strict/check_projections.py .srbl/write-ttl --only write-ttl`
in a fresh output directory. The fixture has a persistent write followed by a
threshold renewal and a limited renewal, plus a temporary write followed by
two threshold renewals. The compiler projection requires an Env, an i128
input, u32 arguments, a unit return and one direct write followed by one or
more renewals of the same unit enum key and durability. Arguments can be
reordered or reused.

Under the restored-ledger model, successful transactions read back the
input, preserve unrelated ordinary slots and fold deadlines in call order.
Failure restores both storage projections and identifies either a failed
write or the failing extension after a successful prefix. The guest theorem
reports the rolled-back state from that prefix. This projection does not
cover dynamic keys, instance writes, arbitrary intervening calls, metering
or production host correspondence.

### Argument-built enum keys and stored records

Run `python3 -B experiments/strict/check_projections.py .srbl/keyed --only keyed`
from a fresh output directory. Set `SRBL_KEYED_RUN=.srbl/keyed/keyed` when
running `python3 -B cli/test_keyed_storage.py` against that capture.

The direct storage projector tracks positional enum fields from typed
endpoint arguments through Charon moves and copies. It checks the Rust
field types and order and the matching Wasm ABI. In the fixture,
`exists(id, owner)` addresses `Pair(owner, id)`. The persistent setter
accepts a complete `Position` record and the getter returns an optional
record. The presence check uses temporary storage and removal uses instance
storage. Each endpoint has a separate projection.

Lean checks guest admission, restoration of both storage projections on
failure, and return encoding on successful export. The setter also checks
the resulting state, immediate readback and preservation of other slots.
The supported shape is a direct call with one local enum constructor built
from inputs. Computed keys, record updates in closures, instance flush,
resource costs and production execution correspondence remain open.

### Keyed transaction histories

For each direct getter SRBL selects direct setters and removals from the
same extraction with the same durability, key type and variant. Setters
must use the getter’s stored value type. The replay subject includes each
selected writer trace. Strict inspection recomputes this list and checks
the proof subject against it.

In `KeyedStorage.rs`, the `position` history includes `save(owner, position)`,
`replace(position, owner)` and `erase(owner)`. The temporary presence check
and the instance removal are outside that history. Five generated claims
cover this composition.

* `History.binding` connects each decoded call to its typed edit.
* `History.read_history` proves that every call has one outcome and the
  getter observes the last successful edit of the queried key. It retains
  the initial read, including errors, when no matching edit succeeds.
* `History.return_history` checks guest readback and frame extension given
  successful getter evaluation and output encoding.
* `History.disjoint` preserves the full typed read across edits of other keys.
* `History.preserves` requires the initial predicate and a proof for each
  successful matching edit. This conditional induction rule leaves those
  business requirements open.

The sequence has arbitrary finite length. Calls use decoded inputs in a
fixed restored context, with a separate transaction for each edit. The
model permits another transaction after failure. The history covers only
the enumerated operations. Ledger advancement, interleaved external calls,
instance flush, fees, budgets and source correspondence remain separate.

### Adaptive queries and external invocations

The getter also receives two claims for finite scripts. Each step may select
the next operation using its actual typed return or error. The script runs
each write, query or external invocation in a separate modeled transaction.
The invocation itself enters a child frame. The history checks every query
receipt and the final read against the predicted value.

* `History.adaptive_calls` accepts a supplied dispatch. For every successful
  child body, the caller must prove that the queried raw slot is unchanged.
  Reentry rejection and child failure use the modeled rollback rules.
* `History.foreign_edits` discharges that premise for a direct typed set or
  removal using the selected edit in a different storage namespace. The
  caller supplies the target and chooses ordinary or recovering invocation.
  This models an edit under the child context. It does not infer a deployed
  implementation from the target function name or argument list.

The SDK library additionally provides `Interleave.recovered_retry` and
`Interleave.abort_no_retry`. For an admitted invocation with a failed
child, these check an error-driven fallback policy. A recoverable error
returned by try-invocation selects a new write using the error code. A
fatal error or failure of ordinary invocation skips that write. Both paths
query the resulting storage and retain the exact query outcome. These
are reusable library lemmas, separate from the generated receipt claims.
The storage conclusions do not assert that diagnostic events, authorization
or resource counters are unchanged. Production dispatch, budgets and
advancement between ledgers remain open.

### Resolving calls to extracted writers

The getter history also includes a resolver for the selected writer family.
Given a contract ID and a modeled invocation, it matches the ABI method
name and exact arity, decodes each runtime value using its ABI input codec,
and re-encodes the call to check canonical equality. Duplicate writer names
stop generation. The resolver is stricter than a decoder that accepts
multiple representations of the same value.

* `dispatch_roundtrip` and `dispatch_exact` prove that resolution to a
  writer is equivalent to the supplied invocation being that writer’s
  canonical encoding at the given ID.
* `dispatch_rejected` proves that an unmatched request gives `none` and
  leaves the entire state unchanged. This is a local resolution failure.
  SRBL makes no claim about how a production host would handle it.
* `dispatch_bound` checks the resolved child execution against the projected
  edit. `dispatch_frame` proves slot preservation at another contract ID.
* `dispatch_history` requires each external receipt’s request to carry proof
  of resolution. This prevents a caller from supplying a different writer
  for a method name or arguments inside that history.

The keyed fixture appends `KeyedDispatchChecks.lean` to the replayed getter
for independent checks of method names, both argument orders, malformed
inputs and rejection before mutation. The modeled ID is supplied by the
caller. These proofs do not establish which Wasm is deployed there, or
cover other methods, raw guest handles, execution costs or VM dispatch.

### Checking the installed code digest

For a direct getter with compatible writers, strict verification pins
`dispatch_wasm` to the scanned Wasm artifact. Inspection checks its bytes
against the package and schema digests and regenerates the embedded
`artifactHash`. An absent or malformed SHA-256 pin prevents generation.

`History.runInstalled` is a separate entry point for one invocation on a
restored ledger. It resolves the executable using `Host.Dispatch.resolve`
(including external references and footprint checks), requires a code entry
with actual bytes, and recomputes the digest using the Lean SHA-256 model.
The instance’s resolved hash and the code digest must both match the pin.
A hash-only code marker is insufficient. The canonical argument check then
selects a writer. Accepted calls use the modeled host registry and ordinary
or recovering invocation. The selected handler has checked frame and event
effects.

* `installed_identity` binds any returned response, including host errors,
  to the resolved executable, stored bytes, digest and canonical invocation.
* `installed_rejected` returns the unchanged state and no local response
  for an unverified installation or unresolved writer.
* `installed_bound` equates this route to the decoded writer invocation
  given valid public symbol and reentry checks.
* `installed_frame` preserves the queried slot in a different namespace
  under those same preflight conditions.

Existing decoded histories do not automatically check deployment on each
step. The guard checks the supplied state each time `runInstalled` is used.
The ledger snapshot, restoration, SHA-256 implementation correspondence
and collision resistance remain assumptions. Matching hashes do not
establish compiled Wasm semantics, VM execution or resource equivalence.

### Rechecking code throughout a history

Use the generated `History.installedStep` with
`SorobanLean.SDK.PinnedDispatch.History.execute` to check a sequence against
the pinned Wasm. Each local query and direct edit checks the current
contract’s installation before invoking its decoded action. Each external
request runs `runInstalled` against its own target. The next request can
depend on the actual result, including a local rejection. A rejected
attempt leaves the snapshot unchanged. A dispatched host error is a
separate outcome.

`installed_history` proves that every receipt meets `installedSpec` in the
state reached at that step. This includes the code digest and resolved
executable for every admitted call, exact typed read and edit behavior,
and canonical external arguments. `installed_separation` covers external
slots in another namespace even when symbol or reentry preflight fails.
`installed_no_effect` proves that a rejected external request has no effect.

A script may supply a snapshot update at a boundary. The log records both
snapshots. The next call checks the new deployment and cannot reuse a
previous admission. These updates are explicit inputs. Their authenticity,
time progression, restoration and upgrade authorization remain external.
The fixture checks admission followed by rejection of all three kinds of
requests after a change, and a fresh successful admission after restoration.

The reusable Lean rule `Checked.preserve` lifts an invariant on a typed read
through such a log. The caller must establish the initial predicate,
preservation at each boundary, the predicate for matching successful edits,
and preservation by external invocations of the same contract. Rejections,
failed local edits, queries, disjoint edits and separate-contract invocations
need no additional preservation premises. This rule does not establish a
business predicate automatically.

### JSON predicates on keyed records

The strict transition pass specializes a locked contract invariant when
all observations are integer fields of one record and the storage name
matches the getter’s ABI name. It reuses the contract expression compiler
and projects the actual typed record into its mathematical integer fields.
Supported fields are signed or unsigned 32, 64 and 128 bit integers.
The proof is universal in the getter’s key arguments.

The interpretation requires a present record. Absence and decoding errors
do not establish the policy. This is an explicit modeling choice for the
conditional proof. A getter name alone cannot establish storage layout or
user intent. Other expressions retain their general invariant obligations.

The `position_limits` fixture requires a nonnegative balance and an
`updated_at` value at most 4294967295. Run it in a fresh output directory
from the repository root with the offline dependencies installed.

```bash
out=$(mktemp -d)
mkdir -p "$out/contract/src"
cp experiments/strict/KeyedStorage.rs "$out/contract/src/lib.rs"
cp experiments/strict/Contract.toml "$out/contract/Cargo.toml"
cp experiments/strict/contract.lock "$out/contract/Cargo.lock"
SRBL_HOME="$PWD" CARGO_NET_OFFLINE=true python3 -B cli/srbl.py repo \
  --workspace "$out/contract" --spec experiments/strict/KeyedStorage.json \
  --strict --out "$out/run" --json > "$out/result.json" || test "$?" = 3
python3 -B experiments/strict/check_keyed_policy.py "$out/run"
```

The expected verdict is incomplete. `policy_committed` splits by key
equality, and `policy_failed` proves preservation on failure. The three
`policy_writer_*` claims reduce successful matching writes to the actual
input record, or to false for removal. A successful matching erase cannot
preserve this policy. The theorem does not establish that erase is reachable.
`policy_history` composes the rule for installed histories under explicit
initial, writer, snapshot and same-contract invocation premises.

The getter’s `record_policy` in the transition report lists each selected
writer and its remaining premise. Strict inspection regenerates the policy
and writer list from the locked specification, schema and compiler capture.
The Markdown and JUnit reports keep those premises open. These conditional
proofs never promote the contract-level verdict.

### Proving the writer premises

`ConstructedStorage.rs` uses the same `KeyedStorage.json` predicate.
Run `python3 -B experiments/strict/check_projections.py .srbl/record/new-run --only constructed`
with a fresh output directory. The fixture has three endpoints. The getter
requires a present position, a nonnegative balance and an update time at
most 4294967295. The deposit method sets the balance to the supplied
amount. It does not increment a previous balance.

The extractor associates named integer fields with literals, direct
arguments or supported lossless unsigned widening casts. A range check
selects proof attempts for field comparisons against integer literals.
Only replayed Lean claims discharge the corresponding writer obligations.
Both reset and deposit satisfy the predicate for all inputs. Lowering the
time bound to 4294967294 leaves deposit open because its time argument
can reach 4294967295.

`policy_local_history` proves preservation for any finite list of the
modeled writes starting with a valid position. It does not prove that a
position exists at deployment.

For an arbitrary starting state, including a missing position,
`policy_initialized_history` requires a successful write to the queried
key, followed by any finite list of modeled writes.
`policy_initialized_installed` requires that the installed step return a
successful write receipt for that key. The remaining script may branch on
results. It requires preservation across snapshot changes. Neither theorem
guarantees that the first write will succeed.
The report retains the initial-state obligation for histories without
this first write and credits initialization only after both claims replay.

When all selected writers satisfy the predicate, `policy_same_contract`
discharges the same-contract premise for calls through the installed
writer registry. A failed preflight preserves the slot. For a prepared
call, the proof uses the resolved edit on success and the restored read on
failure, including recovered errors. Unrecognized or unpinned calls are
rejected by this model. This does not cover arbitrary VM execution or
establish that a particular reentrant call is permitted.

### Checking restored snapshot boundaries

`policy_snapshot_history` and `policy_snapshot_initialized` replace the
abstract preservation premise with the executable `checkBoundaries` test.
It examines every boundary receipt in the modeled script. Ordinary call
receipts are covered by the installed execution proof. A script without
boundaries passes the test automatically.

For each boundary, the contract ID must stay fixed, the ledger sequence
must not decrease, and the queried slot must remain readable with the
same encoded payload. Other slots, read permissions elsewhere and the
entry deadline may change. For temporary and persistent storage the
post-state entry must have a deadline at or after the new sequence. For
instance storage the entry must be present in the supplied restored frame.
This check does not authenticate snapshots or derive restoration and
instance availability from a ledger close. It is sufficient for read
preservation. A rejected boundary may still preserve the user predicate.

Run `lake env lean tests/host/SnapshotRead.lean` for executable examples.
The report leaves snapshot changes open until concrete evidence is supplied.

The 52 replayed claims cover the extracted transition model. Rust
translation correctness and production host correspondence remain separate.

### Arithmetic across record fields

Run `python3 -B experiments/strict/check_projections.py .srbl/record/arithmetic-run --only constructed --arithmetic`
with a fresh directory to replay `RecordArithmetic.json`. This specification
keeps both original field bounds and adds four tight integer bounds.

- `2 * balance + updated_at ≤ 36893488151714070525`
- `balance - updated_at ≥ -4294967295`
- `balance * updated_at ≤ 79228162495817593515539431425`
- `(balance - updated_at) * updated_at ≥ -18446744065119617025`

The selector combines terms referring to the same Rust input before
computing bounds. Separate fields of a directly supplied record have
independent ranges from the ABI. It handles addition, subtraction and
multiplication by integer literals on either side. Boolean combinations
use sufficient conditions, so a valid implication may remain open.
For products of variable expressions, the generator recursively bounds
each operand. Lean checks the operand bounds and all four endpoint
products using `SorobanLean.SDK.RecordBounds.product`. This works with
negative operands and nested products. The interval calculation can lose
correlations between factors, so it may leave valid properties open.
The arithmetic describes mathematical integers after decoding. It does
not establish that equivalent Rust arithmetic would avoid overflow.

The 52 statements replayed for this stronger policy overlap the previous
fixture's coverage. Tightening any arithmetic bound by one leaves the
deposit premise open while reset still satisfies the predicate.

### Checked arithmetic before a storage write

Run `python3 -B experiments/strict/check_projections.py .srbl/record/computed-run --only computed`
with a fresh directory. In `ComputedStorage.rs`, deposit stores the product
of the amount and timestamp as a synthetic arithmetic example. Charon
records two widening casts followed by a multiplication with overflow
mode `Panic`. The amount is a u64 and the timestamp is a u32.

The direct record projector accepts a checked i128 addition, subtraction
or multiplication of two operands widened from u32 or u64 when their
full ranges fit. It rejects a potentially overflowing product, a wrapping
mode or a discarded arithmetic result. This path does not model a reachable
arithmetic panic. The synthetic u64 by u64 control stays unsupported.

For each computed field, `arithmetic_exact_*` proves that checked evaluation
succeeds and that decoding the constructed field yields the integer result.
`set_committed` links the same record to the modeled read after a successful
write. The getter history rechecks the arithmetic claim in the corresponding
writer namespace. The compiler capture and interpretation of its operators
remain trusted. The proof does not establish equivalence of compiled Wasm,
Rust panic handling or production resource charges.
