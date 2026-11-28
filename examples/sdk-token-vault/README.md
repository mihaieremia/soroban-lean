# Verify a linked SDK vault and token

From the repository root, build both contracts with Stellar CLI 28.0.0 and Rust 1.95.0. The proof pins the resulting Wasm hashes. Install the Rust `wasm32v1-none` target for this toolchain before building.

```sh
(cd examples/sdk-token-vault && RUSTUP_TOOLCHAIN=1.95.0 stellar contract build --locked)
outputs=examples/sdk-token-vault/target/wasm32v1-none/release
python3 scripts/prove_wasm.py \
  --wasm "$outputs/proof_sdk_vault.wasm" \
  --linked-wasm "Token=$outputs/proof_sdk_token.wasm" \
  --output .soroban-lean/sdk-token-vault --name SdkTokenVault \
  --proof examples/sdk-token-vault/WasmProof.lean \
  --theorem SdkTokenVault.deposit_and_rollback \
  --theorem SdkTokenVault.deposit_amounts
```

The theorem checks two exact SDK-built binaries against the protocol 30 Lean linked execution model. The initialized donor and vault token balances are 100 and 10, and the donor's receipt starts at 7. An authorized deposit of 25 produces balances of 75 and 35 and updates the receipt to 32. A root grant without the matching token-transfer child fails authorization. With both grants, an explicit vault error after the transfer and receipt write also fails. Lean proves equality of the entire ledger before and after each failed invocation.

The second theorem covers every deposit amount from 0 through 100 with matching root and child grants. For amount `a`, the donor balance is `100 - a`, the vault balance is `10 + a`, and the receipt is `7 + a`. Lean checks all 101 amounts for the specified starting ledger.
