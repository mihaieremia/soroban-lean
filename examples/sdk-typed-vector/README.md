# Verify a typed SDK vector pop

Install Stellar CLI 28.0.0, Rust 1.95.0, and its `wasm32v1-none` target. Set `AENEAS_HOME` to the pinned release directory as described in the [extraction setup](../../README.md#extract-rust-code-to-lean).

Run the audit from the repository root.

```sh
python3 scripts/prove_sdk_wasm.py \
  --workspace examples/sdk-typed-vector --source src --source build.rs \
  --rust-toolchain 1.95.0 --artifact proof_sdk_typed_vector.wasm \
  --name SdkTypedVector --proof examples/sdk-typed-vector/WasmProof.lean \
  --theorem SdkTypedVector.WasmProof.wasm_agrees \
  --aeneas-home "$AENEAS_HOME" --rust-root proof_sdk_typed_vector::pop_status \
  --wasm-bridge examples/sdk-typed-vector/WasmBridge.lean \
  --wasm-bridge-theorem SdkTypedVector.WasmBridge.wasm_returns_source_status \
  --output .soroban-lean/sdk-typed-vector
```

The audit rebuilds the pinned SDK 29.0.1 contract twice and checks the exact Wasm against `SDK.Vector.try_pop_front` in the Lean VM. The fixture uses a 4 KiB stack. The four inputs cover an empty vector, valid U32 heads, a Boolean head that fails conversion, and a mixed tail. Lean checks all returned fields, including the complete remaining vector. Conversion failure preserves the original vector.

The Aeneas theorem links the Rust `pop_status` function to the first two fields returned by the Wasm. The collection operation itself uses the existing Lean host and SDK models. The audit report is `source-reproduction.json`.
