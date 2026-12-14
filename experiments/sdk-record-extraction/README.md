# Extracted registry conversions

Run from a primed checkout with the pinned Aeneas and Charon binaries in
`AENEAS_HOME`, the Lean bridge and cached Rust dependencies. Choose a new
directory. A shared Cargo cache is optional.

```bash
python3 -B experiments/sdk-record-extraction/replay.py .srbl/record-check
python3 -B experiments/sdk-record-extraction/test_record.py .srbl/record-check
```

The runner uses [Fixture.rs](../strict/Fixture.rs) unchanged. It removes the
cdylib target from a copy of the manifest so Charon can compile the rlib for
`wasm32v1-none` without linking contract exports. The SDK lock is unchanged.
The checked-in schema came from the strict fixture's ABI, Rust declarations
and macro expansion. It is pinned separately from the extraction. The runner
regenerates 41 codec statements from that schema and checks their type hashes.
It does not establish that the rlib and deployed Wasm are equivalent.

## Evidence

Aeneas translates all six local TryFromVal methods for Position and DataKey
(decode, encode and borrowed encode). [Proof.lean](Proof.lean) checks 48 statements. The encoder and decoder
theorems connect the four field positions to the generated Position codec.
The decoder admits sorted maps with extra fields when the sparse scan agrees
with the SDK buffer. Separate statements cover conversion errors, failed
unpacking and map creation. Both key encodings are related to the generated
DataKey codec. Their admitted words remain distinct when the frame grows.

The read theorem follows the extracted external wrapper through argument
conversion, persistent storage access, map lookup and the optional result.
It distinguishes missing storage, a missing entry and a returned position.
It assumes SDK callback behavior for this invocation. The storage and wire
relations are hypotheses. No proof of production state transitions follows.

Five controls independently modify the translated implementation. One
exchanges balance and rewards in the outgoing array. Another changes the
storage read from Accounts to TotalSupply. The third forces the Option encoder
to take the None branch for all inputs. The fourth switches the read to temporary storage.
The fifth changes the initial supply from zero to one. Lean must compile each modified
module and reject the unchanged claims against it.

## Extracted adapters and optional returns

The runner verifies the declaration, source path, line and structured body
of 28 adapters. These cover Rust Option branching and residual propagation,
SDK argument and result dispatch, TryIntoVal, IntoVal, FromVal and both
directions of the Option codec. They also include persistent storage access,
map lookup, cloning and infallible unwrapping. The receipt records the list under
`extracted_adapters`. Only the Option encoding direction has dedicated
return-value theorems here.

* `read_present` and `read_missing` reduce the extracted Rust branch and
  residual bodies. No callback assumption chooses the branch.
* `publish_some` shows that returning Some runs the extracted Position
  encoder and passes its result to the unwrap callback. An outer failure
  propagates and a Rust conversion error reaches that callback.
* `publish_none` resolves the SDK's Void constant and converts it to a word
  before unwrapping. The actual Void word and successful unwrap remain
  explicit per-call requirements in `read_abi`.
* Generic storage laws cover presence, absence, failed host calls and
  write outcomes for arbitrary conversion dictionaries. The registry laws
  specialize reads to Accounts and distinguish missing keys, failed map
  access and invalid record conversion. `read_abi_from_host` assumes raw
  host responses, environment, conversion and unwrap facts. It checks the
  returned word under compatible frame extension. No ledger update,
  rollback, metering or production object representation is proved here.
* `new_accounts` reduces map creation to environment cloning and the
  `map_new` host callback (`Calls.external169`). `initialize_writes`
  follows the extracted initializer through the Accounts write and then
  the zero TotalSupply write. Success and either failure are checked
  given the specified conversions and raw put results. These pure calls
  carry no ledger state between writes.
* The 279 signatures cover the entire module, including unused methods.
  A lower count alone does not measure production equivalence.

## Generating the ledger transition

The [initializer extractor](../../cli/srbl_core/storage_transition.py) reads
the original structured LLBC before descriptor expansion. It resolves the
inherent method by its full path, follows local references and promoted
constants, checks the generic types at each set, and records the ordered
calls, compiler declaration IDs, statement IDs and spans in `transition.json`.
It emits `GeneratedLedger.lean` with typed cells, values and an action.
The receipt pins both files. The comparison command regenerates them from
the compiler output in each trial.

The supported shape is a straight-line, unit-returning initializer taking
an Env. It recognizes SDK storage selectors and set, unit enum keys, empty
address-to-record maps and signed 128-bit constants. The registry replay
exercises two persistent writes. Other storage classes, arbitrary write
counts and other type layouts need their own qualification. The extractor
also follows structured local functions and inherent methods,
including shared references, with a separate local environment per call.
Each nested write includes the declaration path from the root method.
Concrete type parameters and SDK IntoVal bounds can pass through nested
calls. The trace records each concrete instantiation. The extractor checks
the implementation head and forwarded clause types, while the conversion
body and its dependencies remain separate proof obligations.
Run `python3 -B experiments/strict/check_helpers.py` for the nested
registry fixture and mutation checks against the direct ledger lock.
Recursion, mutable references, unknown calls,
control flow and unsupported value shapes stop projection. The extractor
relies on well-formed compiler input and the pinned dependency identities.
It does not prove arbitrary MIR equivalence, ownership or cleanup semantics.

## Conditional ledger projection

[StateProof.lean](StateProof.lean) adds two separately pinned statements.
The first proves that the generated DataKey codec assigns different slots
to Accounts and TotalSupply. The second combines the extracted initializer
with [ordered writes](../../SorobanLean/SDK/OrderedWrites.lean). It covers
all outcomes of the two modeled writes after successful setup.

* The Accounts word must admit as the empty map. The supply word must
  admit as signed 128-bit zero. Each key must admit as its generated
  enum encoding. The second conversion is needed only after the first
  write succeeds.
* For each reached write, `RawPut` assumes that the extracted host callback
  agrees with the modeled persistent put at that state and with a supplied
  mapping from host errors to Aeneas failures. The second put uses the
  intermediate state. The proof does not establish that production error
  mapping, frame construction, metering or callback implementation.
* Success gives both typed readbacks. Failure gives the mapped error and
  restores the initial storage and contract TTL views. This is a result
  about the decoded transaction model. The extracted function alone has
  no state result.
* An independent sixth control changes a promoted LLBC constant to one
  in a copy used only by the transition generator. The changed module
  must compile and the original refinement of the unchanged Aeneas code
  must fail.

## Trusted transformations and remaining obligations

* [lower.py](lower.py) copies immutable KEYS and CASES initializer operations
  into their use sites, renumbering locals, regions and statement IDs. The
  pinned trace includes nine uses across six consumers, including promoted
  initializers. This avoids Aeneas's unsupported global reference arrays.
  It assumes read-only use with no observable pointer identity or escaping
  references. The transformation itself has no Rust refinement theorem.
  Blanket anonymous constant inlining is disabled.
* [bind.py](bind.py) gives each of 32 external types a distinct one-word
  carrier. It turns 279 external operations into explicit parameters.
  `callbacks.json` maps original names to those parameters. Lean checks the
  module with an explicit error type on the DataKey residual and parentheses
  on the FnOnce receiver. None of the parameters supplies a host proof.
* `callbacks_nonempty` uses failing methods as a witness to the interface
  type only. No theorem assumes that witness implements successful calls.
  The success cases require concrete scalar conversions, address admission,
  sparse unpack or map construction and output admission. These assumptions
  have yet to be discharged together against the SDK and production host.
* The runner checks both original and lowered MIR fingerprints, generated
  files, model dependencies and theorem types in two separate directories.
  The fixed identifiers and initializer checks are specific to this revision.
  Any changed descriptor, dependency or unsupported shape requires review.
  The receipt stays conditional. It gives no credit for production imports,
  endpoint equivalence, DataKey case semantics or compiled execution.

## Compare a strict run

Use the same strict registry revision for both runs. Pass the strict run's
directory containing `hybrid.json` and the paired experiment directory.

```bash
python3 -B experiments/sdk-record-extraction/compare.py \
  .srbl/strict-example/run .srbl/record-check
```

This checks the source, macro expansion, schema, Wasm identity, statement
inventory and model dependency hashes. It also checks the experiment's
translation and theorem hashes against the checkout. It checks all six
control receipts and lists open obligations for both endpoints. It inspects
existing evidence. It leaves the strict verdict and registry unchanged.
Run the paired proof checker and structural tests first.
