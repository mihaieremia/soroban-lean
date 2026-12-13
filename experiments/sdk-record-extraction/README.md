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
(decode, encode and borrowed encode). [Proof.lean](Proof.lean) checks 22 statements. The encoder and decoder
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

Two controls independently modify the translated implementation. One
exchanges balance and rewards in the outgoing array. The other changes the
storage read from Accounts to TotalSupply. Lean must compile each modified
module and reject the unchanged claims against it.

## Trusted transformations and remaining obligations

* [lower.py](lower.py) copies immutable KEYS and CASES initializer operations
  into their use sites, renumbering locals, regions and statement IDs. The
  pinned trace includes nine uses across six consumers, including promoted
  initializers. This avoids Aeneas's unsupported global reference arrays.
  It assumes read-only use with no observable pointer identity or escaping
  references. The transformation itself has no Rust refinement theorem.
  Blanket anonymous constant inlining is disabled.
* [bind.py](bind.py) gives each of 35 external types a distinct one-word
  carrier. It turns 290 external operations into explicit parameters.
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
