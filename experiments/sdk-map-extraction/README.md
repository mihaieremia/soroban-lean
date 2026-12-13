# SDK 30.0.0 map extraction

From a primed checkout, use a fresh output directory.

```sh
python3 -B experiments/sdk-map-extraction/check.py --out .srbl/sdk-map-first --controls
```

An optional `--cargo-target PATH` reuses a trusted local Cargo cache. The
runner uses the strict synthetic fixture's pinned dependencies, with the
package renamed for this experiment. It extracts generic Rust wrappers and
the dependency bodies for `Map::set`, `Map::try_get`, `Map::get`,
`Map::env`, the `Some` conversion closure and `unwrap_infallible`. It checks
the compiler source spans and locks the structured Charon output, all
four Aeneas source modules, external bindings and theorem statements.
The two generated implementation modules are compiled unchanged. The
external types and functions are supplied only in their Aeneas templates.

Both native and wasm32v1-none Rust configurations replay the same 16
Lean statements. They cover ordered dictionary dispatch, short circuiting,
failure propagation, missing keys, conversion rejection, correspondence to
the decoded map model, typed readback with unrelated-key preservation, and
the change in a projected integer sum. The latter uses the previous value
in the input map. Arbitrary host callbacks and arbitrary conversion
dictionaries appear in the dispatch theorems. In the typed specialization
they are instantiated with the decoded host model and supplied ValCodec
witnesses. The spare-slot premise of `roundtrip` makes success constructive.

The native unwrap implementation uses the Aeneas standard model for Rust
Result.unwrap. On the Wasm target Aeneas rejects the SDK's branch that
calls wasm32::unreachable with an enum expansion error. Only this
`UnwrapOptimized::unwrap_optimized` helper is selected as opaque by Charon.
`WasmUnwrap.lean.in` models its success and panic branches. The runner
records that extra assumption. This is target-specific Rust extraction,
with no compiled binary equivalence claim.

Host object handles are abstracted as immutable lists. Values and booleans
are decoded. Unused external types in the environment superclass are
represented by Unit and listed in the report. The witness implements only
the conversion methods reached by these bodies. Calls to the host are
pure callbacks in this model. Their failures use Aeneas outer errors,
including a supplied projection from modeled host errors. Exact host error
payloads, charges, allocation, mutable environment effects, compiler
correctness and production conversion implementations remain assumptions
or separate obligations.

With controls enabled, independent copies swap the native host put
arguments and negate the Wasm membership response. The runner recompiles
the modules and requires rejection of the proof for each changed binding.
Neither mutation affects the unmodified positive run.
