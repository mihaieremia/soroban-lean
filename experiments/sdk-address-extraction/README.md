# SDK 30 Address conversion

Use a primed checkout with the Rust dependencies, Charon, Aeneas, Lean
and the bridge pinned by the extraction checker. Set `AENEAS_HOME` and
choose a fresh output directory. Run from the repository root.

```bash
python3 -B experiments/sdk-address-extraction/address_check.py --out .srbl/address-review
python3 -B experiments/sdk-address-extraction/test_address.py .srbl/address-review
```

[AddressProof.lean](AddressProof.lean) checks 12 statements against the
`wasm32v1-none` Rust translation. For every 64-bit input the SDK conversion
tests the address tag. Encoding preserves the word. A tag alone cannot
establish that a handle denotes a live address. The proof includes the
word 77 in an empty frame as a witness to this distinction.

The [object frame laws](../../SorobanLean/SDK/ObjectFrame.lean) relate
successful admission to the address tag and preserve admission when
tables grow. Allocation and round trip assume both table lengths are
below 2^31. These proofs use the Lean guest frame model.

The checker pins crate inputs, macro origins, translated bodies, generated
modules and statement digests. It aliases the SDK Bool metadata to avoid
a name collision. The 220 unused SDK environment methods and one debug
formatter are opaque with panic bodies. They provide no host specifications.
The negative control changes the address tag test to the map tag and
requires Lean to reject the proof.

To specialize a generated schema, use the shared binder and a fresh path.

```bash
python3 -B experiments/sdk-val-extraction/bind.py --address \
  --schema "$SCHEMA" --out .srbl/address-binding-review
```

Only direct Address positions qualify. The binder repeats extraction and
proof checking in two directories. The evidence assumes the pinned compiler,
Charon, Aeneas and scalar semantics. It leaves endpoint dispatch, compiled
Wasm, host memory, metering and production import equivalence open.
