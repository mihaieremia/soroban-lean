# Write a persistent limit

Write 10, read it back, then write 20. The Wasm test checks that the same contract returns 20 on the next read.

The Lean proofs check the storage model for the same Rust contract. A successful write is visible to the next call, leaves other slots alone, and stores a `u32`. If a write fails, the model keeps the original state.

From the repo root, after [setting up srbl](../../cli/README.md):

```bash
srbl verify --manifest examples/storage-contract/srbl.json --require-coverage
```

The proof uses an audit adapter to make storage changes explicit. Matching that adapter to the Soroban SDK and deployed Wasm remains an assumption. The Wasm test checks the compiled contract on the inputs above.

[Rust contract](contract/src/lib.rs) · [Lean proof](lean/StorageContractProof.lean) · [Storage bindings](lean/StorageContractAeneas/FunsExternal.lean)
