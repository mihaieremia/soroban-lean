# Compare generated record codecs to native and Wasm SDK behavior

From a primed checkout, use a fresh output directory.

```bash
python3 -B scripts/compat/test_codec_differential.py
python3 -B scripts/compat/codec_differential.py --out .srbl/codec-samples
```

Add `--clean-replay` to re-extract the compiled interface and run two independent
source builds of the generated model proofs with locked theorem type hashes.
This flag is expensive. The default checks the generated model using the
checkout's Lake dependencies and records `model_replay: not_requested`.

The runner builds [Fixture.rs](Fixture.rs) with the locked SDK 30.0.0 and
uses the protocol 30 enforcing [host harness](../wasm/host30/main.rs).
The 32 rows combine both signed i128 bounds, zero and a positive value,
booleans, absent and present optional fields, and two enum variants.
Native Rust must round-trip each typed value. Each compiled Wasm call must
return identical XDR bytes. Lean separately constructs the corresponding typed
example, uses the generated encoder to compare bytes, and decodes each
observed value before checking its re-encoding.

Five additional probes encode native SDK test values as XDR, then pass
those bytes to Wasm and Lean for comparison. The driver adapts a local
copy of the pinned host harness to invoke the second contract entrypoint
and binds each observation to the SHA-256 digest of the input and Wasm. The probes cover sparse projection, a field
of the wrong type, a missing required field, a malformed variant payload
and an unknown tag. The Wasm probe returns the normalized typed value on
success and Void for a recoverable conversion error.

The unknown tag exercises two distinct host lookups. Native SDK lookup
panics with Value.InvalidInput. Wasm lookup in linear memory reports
Value.MissingValue. The basic model codec only records rejection.
[EnumBoundary](../../SorobanLean/SDK/EnumBoundary.lean) separately checks
the target-specific failures using the generated enum adapter and case names. A
malformed payload under a known tag is a recoverable conversion error in
both targets. All rejection guards require successful XDR parsing first.

Three deliberate mismatches must fail the intended Lean guards, including
a control that substitutes the native failure code for the Wasm code. The report
records observed bytes by digest, generated theorem type hashes, and the
Wasm digest. Inspect `native.txt`, `host.txt`, `probes.txt`, `unknown-tag.log`,
`schema.json`, `CodecProof.lean` and `report.json` in the output directory.

This is sampled execution agreement with decoded codec models. The check
leaves universal SDK and host correspondence open and makes no claims about
production resource costs, nested conversion failures or storage effects.
