# Write a persistent limit

Write 10, read it back, then write 20. The Wasm test checks that the same contract returns 20 on the next read.

The contract also lets an author announce a value. The Wasm test checks that an authorized call emits one `LIMIT` event with the supplied value and a denied call emits nothing.

Lean checks exact read-back, storage isolation, and rollback. It also checks the event payload, authorization failure, and storage type preservation across any sequence of the three modeled endpoints.

From the repo root, after [setting up srbl](../../cli/README.md):

```bash
srbl verify --manifest examples/storage-contract/srbl.json --require-coverage
```

The proof uses an audit adapter to make host effects explicit. Matching that adapter to the Soroban SDK and deployed Wasm remains an assumption. The Wasm tests check the compiled contract on concrete inputs.

[Rust contract](contract/src/lib.rs) · [Lean proof](lean/StorageContractProof.lean) · [Storage bindings](lean/StorageContractAeneas/FunsExternal.lean)
