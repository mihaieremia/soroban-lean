# Verify a linked SDK vault and token

Install Stellar CLI 28.0.0, Rust 1.95.0, and the Rust `wasm32v1-none` target. Then run this command from the repository root.

```sh
python3 examples/sdk-token-vault/prove.py --output .soroban-lean/sdk-token-vault
```

The command builds both contracts in two temporary workspaces with separate Cargo target directories. It compares the Wasm files byte for byte, then checks the linked Lean theorems against those files.

After the audit passes, the output contains the exact source snapshot under `source/`. The `source-reproduction.json` report links the source hashes, compiler versions, and Wasm hashes to `wasm-proof.json`. This records build reproducibility in the local environment. Compiler correctness and production execution correspondence remain separate proof obligations.

The audit also writes `host-obligations.json`. It lists the host imports declared by each exact Wasm file, the matching protocol ABI entries, and the registered Lean theorems with their scopes. The report includes imports from all supplied linked contracts. It records protocol eligibility per artifact and lists unmapped imports. The audit checks registered execution claims against the production coverage gate before writing the manifest. The source reproduction report binds the manifest by SHA-256.

For each artifact the SDK audit checks one nonempty `contractspecv0` section against the function exports resolved by the Lean Wasm inspector. Stellar CLI decodes the section as a stream of `ScSpecEntry` values. Each declared function must name a defined Wasm export with one `i64` per spec input and an `i64` result. The audit rejects duplicate names, missing exports, and function exports absent from the spec. The manifest records the section hash, decoded XDR entries, and resolved Wasm signatures. This checks the exported calling convention. The spec's high-level value types still need contract-specific behavior theorems.

The proof uses the Protocol 30 Lean linked execution model. The donor starts with 100 tokens, the vault starts with 10, and the donor's receipt starts at 7. An authorized deposit of 25 produces balances of 75 and 35 and updates the receipt to 32.

`SdkTokenVault.deposit_amounts` checks every authorized amount from 0 through 100. For an amount `a`, the donor balance is `100 - a`, the vault balance is `10 + a`, and the receipt is `7 + a`.

`SdkTokenVault.deposit_rollbacks` checks both rejected paths for every amount in the same range. A root grant without the token-transfer child fails authorization. With both grants, an explicit vault error after the transfer and receipt write also fails. Each case returns the expected error and the complete input ledger, including both contracts' storage. Events are published through successful invocations in this model. Each rejected case returns only the error and the ledger. The fixture leaves the event buffer empty.

## Check the Rust receipt calculation against the linked Wasm

Set `AENEAS_HOME` to the pinned Charon and Aeneas release directory. Follow the [extraction toolchain setup](../../README.md#extract-rust-code-to-lean).

```sh
python3 examples/sdk-token-vault/prove.py \
  --aeneas-home "$AENEAS_HOME" --output .soroban-lean/sdk-token-vault-source
```

The command extracts `proof_sdk_vault::receipt_total` from the captured vault source and checks a theorem about the ordered vault and token Wasm binaries. For every authorized amount from 0 through 100, the modeled deposit returns successfully, updates both token balances, and stores the receipt returned by the extracted Rust function. The initial ledger and authorization grants are the same as in the Wasm-only proof.

A second source theorem checks a one-unit deposit with the receipt already at the U32 maximum. The extracted Rust function reports integer overflow. The linked Wasm traps after the authorized token transfer and preserves the complete input ledger.

The audit records the extracted root, both linked artifacts, and the checked theorems in `extraction.json`. The bridge covers the vault receipt calculation and execution of both binaries in the Lean model. It assumes the fixture's initial ledger. Production execution correspondence remains a separate proof obligation.

## Replay the same artifacts in the native host

Pass the completed SDK audit directory and a local checkout of the pinned Soroban host.

```sh
python3 scripts/test_native_sdk_vault.py \
  --host "$SOROBAN_HOST_CHECKOUT" \
  --sdk .soroban-lean/sdk-token-vault-source \
  --output .soroban-lean/native-sdk-token-vault
```

The replay checks both Wasm hashes and runs the host's enforcing `InvokeContract` XDR entry on the fixture's ledger. It checks the three accounting changes for each amount from 0 through 100. For the same amounts, missing nested authorization and explicit abort return errors without ledger changes or ordinary events. The replay also checks receipt overflow after the token call and an in-invocation CPU budget rejection. The report binds these observations to the model audit. Native execution refinement and Stellar Core ledger application remain open.

## Reuse an earlier Lean build

Pass `--reuse-lean-from` with the path to a trusted local audit package. Write the next audit to a separate output directory.

```sh
python3 examples/sdk-token-vault/prove.py \
  --aeneas-home "$AENEAS_HOME" \
  --reuse-lean-from .soroban-lean/sdk-token-vault-source \
  --output .soroban-lean/sdk-token-vault-source-rerun
```

The rerun rebuilds the Wasm and regenerates the Lean inputs. It copies compiled modules whose Lean sources match by SHA-256. Lake recalculates dependency traces and rebuilds affected modules. The audit theorem checks run again for the new package. The prior package stays intact.

The report lists the modules selected for reuse and the Lean files that changed. When the prior package has a source reproduction report, the new report also lists changed Rust workspace inputs. The same option works with `scripts/prove_sdk_wasm.py` for other workspaces.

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
