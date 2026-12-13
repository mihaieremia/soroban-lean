# Object conversion from a raw word

With the pinned Charon and Aeneas binaries in `AENEAS_HOME`, cached Cargo
dependencies and the Lean bridge installed, replay into a new directory.

```sh
python3 experiments/object-codec/check.py --out .srbl/object-codec-replay
```

The runner uses the ABI experiment's 30.0.1 lock with a separate crate
name. It checks dependency and model sources, production MIR bodies and
macro origins, normalized MIR and unmodified generated Lean hashes, and
four theorem types. Lean checks the proof module's axiom dependencies.
Only a successful replay produces `report.json`.

For every 64-bit input the extracted `Object::try_from(Val)` preserves
the word when the low byte is in 64 through 79 and returns a conversion
error otherwise. The extracted `Object::get_handle` reads the upper 32
bits. The wrapper returns this field exactly when conversion succeeds.

This establishes the word conversion under the Charon, Aeneas and scalar
model assumptions on the default native Linux build. The conversion
does not check the minor field, validate a handle against a frame, or
look up a host object. The theorem does not establish those checks,
production host import equivalence or Wasm compilation correctness.
