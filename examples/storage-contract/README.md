# Source-linked storage example

The [Soroban contract](contract/src/lib.rs) has `set_limit` and `get_limit` endpoints over one persistent `LIMIT` key. Both the production SDK and Aeneas audit builds compile this Rust file. The public endpoints call the same `set_limit_core` and `get_limit_core` functions in both builds.

The production storage adapter calls `env.storage().persistent().set/get`. Aeneas cannot infer the hidden state change from these `&Env` SDK calls. The audit build therefore selects an explicit `&mut Env` adapter, which Aeneas translates into [stateful Lean](lean/StorageContractAeneas/Funs.lean). [FunsExternal.lean](lean/StorageContractAeneas/FunsExternal.lean) interprets its two opaque calls as the Soroban Lean persistent-storage operations for the fixed symbol `LIMIT` and `u32` value codec.

When all features are enabled in the production SDK build, the audit spelling forwards to the normal SDK storage calls. The audit extraction resolves the shim's inherent methods instead; the proof uses their explicit state model.

The [proof](lean/StorageContractProof.lean) checks that the extracted write core has the modeled host effect, a successful write is visible to the next public read, two successive writes are each visible, other storage slots are preserved, and a failed modeled transaction rolls back. It also proves a successful write exists when the storage footprint is writable. The axiom audit permits only Lean's standard axioms.

Run the complete gate from this directory:

```bash
AENEAS_HOME=/path/to/aeneas-release ./run.sh
```

The gate builds and calls the native and Wasm contract, regenerates and compares Aeneas output, then compiles the Lean proof. The Wasm test calls `set_limit`, `get_limit`, `set_limit`, `get_limit` on the same contract instance.

## Trust boundary

This is a proof about the extracted audit core under the explicit external storage model. The production SDK adapter and audit adapter are distinct `cfg` branches. Their correspondence, and the fact that the Soroban host commits the mutated state after the public `set_limit` discards its Rust `Env` return, are **not proved by Lean** here. Native and Wasm tests check those behaviors for selected executions. A claim that the deployed Wasm storage endpoint is formally verified needs a verified adapter/host correspondence and a compiler-to-Wasm argument.
