# Verify a linked SDK vault and token

Install Stellar CLI 28.0.0, Rust 1.95.0, and the Rust `wasm32v1-none` target. Then run this command from the repository root.

```sh
python3 examples/sdk-token-vault/prove.py --output .soroban-lean/sdk-token-vault
```

The command builds both contracts in two temporary workspaces with separate Cargo target directories. It compares the Wasm files byte for byte, then runs both linked Lean theorems against those files.

After the audit passes, the output contains the exact source snapshot under `source/`. The `source-reproduction.json` report links the source hashes, compiler versions, and Wasm hashes to `wasm-proof.json`. This records build reproducibility in the local environment. Compiler correctness and production execution correspondence remain separate proof obligations.

The theorem checks two exact SDK-built binaries against the protocol 30 Lean linked execution model. The initialized donor and vault token balances are 100 and 10, and the donor's receipt starts at 7. An authorized deposit of 25 produces balances of 75 and 35 and updates the receipt to 32. A root grant without the matching token-transfer child fails authorization. With both grants, an explicit vault error after the transfer and receipt write also fails. Lean proves equality of the entire ledger before and after each failed invocation.

The second theorem covers every deposit amount from 0 through 100 with matching root and child grants. For amount `a`, the donor balance is `100 - a`, the vault balance is `10 + a`, and the receipt is `7 + a`. Lean checks all 101 amounts for the specified starting ledger.

## Build and prove another SDK contract

Use `scripts/prove_sdk_wasm.py` with your Cargo workspace and Lean proof. The command captures `Cargo.toml` and `Cargo.lock` from the workspace root. Repeat `--source` for the Rust files, directories, and build inputs the workspace needs.

```sh
python3 scripts/prove_sdk_wasm.py \
  --workspace examples/checked-credit --source src --rust-toolchain 1.95.0 \
  --artifact checked_credit.wasm --name CreditProof \
  --proof examples/checked-credit/WasmProof.lean \
  --theorem CreditProof.WasmProof.credit_cases \
  --output .soroban-lean/sdk-single-credit
```

Use the Wasm filenames that Stellar CLI emits. The primary Wasm file is available in Lean as `CreditProof.Artifact.bytes` in this example. For a linked proof, repeat `--linked-artifact MODULE=FILENAME` in the order used by the theorem. Each linked Wasm file is available under the supplied Lean module name. The proof file can live outside the Cargo workspace.
