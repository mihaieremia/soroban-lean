# Split a fee

The contract caps the fee at the available amount. Ask for a fee of 12 on an amount of 10 and it returns a fee of 10 and a remainder of zero.

Lean proves that the extracted function succeeds for every `u32` input, the fee plus the remainder equals the original amount, and the fee stays within both limits. The Wasm test builds the contract from the same Rust file and tries specific calls.

From the repo root, after [setting up srbl](../../cli/README.md):

```bash
srbl verify --manifest examples/fee-split/srbl.json
```

[Rust endpoint](contract/src/lib.rs) · [Aeneas output](lean/FeeSplitAeneas/Funs.lean) · [Lean proof](lean/FeeSplitProof.lean)
