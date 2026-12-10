# First proof: a storage update

[`LimitProof.lean`](LimitProof.lean) models a small endpoint that writes a `Limit` value to persistent Soroban storage. It uses Soroban Lean's verified key and value codecs instead of defining storage behavior from scratch.

The file proves five things about the endpoint:

1. A writable storage footprint permits a real successful call.
2. A successful update is visible to the next read.
3. The update leaves every other storage slot unchanged.
4. A failed update rolls back the transaction.
5. After two successful updates, the next read sees the second value.

Run it from the repository root:

```bash
lake env lean examples/storage-update/LimitProof.lean
```

Start with `updateLimit_reads_back`. Its proof unwraps the successful endpoint call, then applies the reusable `ledgerGet_after_ledgerSet_same` theorem. The other proofs follow the same pattern with Soroban Lean's storage-frame and atomic-rollback theorems. The final axiom audit checks that these declarations use only Lean's standard axioms.

## Connection to a real contract

This example is a proof about a Lean model. It is **not yet linked to a Rust Soroban contract**.

A source-linked version would extract the actual Rust endpoint with Charon and Aeneas, prove that its `env.storage().persistent().set` call has the `ledgerSet` effect used here (including the same encoded key and value), and then apply these storage theorems to the extracted endpoint. Authorization and any other endpoint effects would need their own proofs. A Wasm test can check the deployed behavior, but it does not replace that correspondence theorem.
