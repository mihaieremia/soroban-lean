# Check the Rust source against the SDK Wasm

Install Stellar CLI 28.0.0 and Rust 1.95.0 with the `wasm32v1-none` target. Install the Charon toolchain and set `AENEAS_HOME` to the pinned Aeneas release directory. Follow the [extraction toolchain setup](../../README.md#extract-rust-code-to-lean).

Run the check from the repository root.

```sh
python3 scripts/prove_sdk_wasm.py \
  --workspace examples/checked-credit --source src --rust-toolchain 1.95.0 \
  --artifact checked_credit.wasm --name CreditProof \
  --proof examples/checked-credit/WasmProof.lean \
  --theorem CreditProof.WasmProof.credit_correct \
  --rust-root checked_credit::credit_amount --aeneas-home "$AENEAS_HOME" \
  --wasm-bridge examples/checked-credit/WasmBridge.lean \
  --wasm-bridge-theorem CreditProof.WasmBridge.credit_amount_matches_wasm \
  --output .soroban-lean/sdk-source-credit
```

The command compares two clean Wasm builds byte for byte. Charon and Aeneas translate the selected Rust function from a third copy of the same captured source. Lean checks the artifact theorem and the source-to-Wasm theorem against the rebuilt Wasm. For every input pair, the theorem matches the Rust result to the exact Wasm export. On overflow, the Rust error corresponds to an `unreachable` trap in the Lean VM.

The output contains the archived source, exact Wasm, generated Lean code, and `extraction.json`. The `source-reproduction.json` report records the source hashes, Wasm hash, and checked bridge theorem. It also records the hash of `extraction.json`. Compiler correctness and production execution correspondence remain separate proof obligations.

Use `--extract-manifest` when the selected Rust root lives in a captured workspace member with its own `Cargo.toml`. For an example with multiple Wasm files, see the [linked vault and token proof](../sdk-token-vault/README.md#check-the-rust-receipt-calculation-against-the-linked-wasm).
