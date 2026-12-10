# Source-linked fee split proof

This example checks one real Soroban contract endpoint from Rust source through Aeneas to Lean.

The contract's [`split`](contract/src/lib.rs) endpoint caps a requested fee at the available amount and returns `(net, charged)`. The real Soroban SDK build and the Aeneas audit build compile **the same Rust file**; the audit manifest changes only the SDK dependency to the extraction shim.

Charon and Aeneas translate that endpoint into [`FeeSplitContract.split`](lean/FeeSplitAeneas/Funs.lean). [`split_conserves`](lean/FeeSplitProof.lean) proves that every result satisfies `net + charged = amount`, `charged ≤ amount`, and `charged ≤ requested_fee`. Its total-correctness specification also proves the endpoint returns successfully for every `u32` input. The Lean axiom audit rejects unsupported proof assumptions.

Run the complete gate from this directory after installing the matching Aeneas release and Lean toolchain:

```bash
AENEAS_HOME=/path/to/aeneas-release ./run.sh
```

The gate builds and calls the native and Wasm contract, regenerates the Aeneas Lean function and checks it against the committed copy, then builds and audits the proof. It needs Stellar CLI 25.2.0 or newer for the Wasm build.

This endpoint performs no storage, authorization, or token transfer. The unused `Env` is interpreted as `Unit` in [`TypesExternal.lean`](lean/FeeSplitAeneas/TypesExternal.lean). The proof covers the extracted Rust method body; the Wasm test checks example invocations of the compiled entrypoint. A full theorem about Wasm execution would also need a compiler and host correspondence argument. For a stateful endpoint, a separate theorem must connect extracted SDK calls to the Soroban host state model.
