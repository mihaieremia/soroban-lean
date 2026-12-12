# Stateful proof templates

Run these checks from the Soroban Lean checkout with the pinned tools.

```bash
srbl verify --manifest examples/storage-contract/srbl.json --require-coverage
examples/storage-contract/additional/check.sh
```

The first command verifies the three exported methods of the one-key Rust example. Its [Lean proof](../lean/StorageContractProof.lean) is a template for adapting an extracted contract. Each theorem depends on the [external bindings](../lean/StorageContractAeneas/FunsExternal.lean) and [declared assumptions](../srbl.json).

| Obligation | Starting point | What to adapt |
|---|---|---|
| Link the write and read | `set_core_eq_host`, `get_endpoint_eq_host` | Use the actual extracted functions, durability and key codec |
| Establish feasibility and read-back | `set_core_can_succeed`, `atomic_set_commits_and_next_reads` | State the footprint and prove the value codec round-trip |
| Preserve other slots and roll back failures | `set_preserves_other_slot`, `failed_set_rolls_back` | Identify the written slot and model the atomic boundary |
| Authorization and events | `denied_announcement_rolls_back`, `announcement_appends_exact_event` | Specify the actor, authorization result, topic, payload and emitting contract |
| Preserve an invariant across calls | `empty_limit_is_typed`, the three preservation theorems and `limit_type_after_calls` | State the initial condition, cover every transition and prove the induction |

The second command checks [TwoKeys.lean](TwoKeys.lean), a **model-only** extension. The Rust example exports no two-key endpoint. Its existing `LIMIT` codec stores a u32 under a symbol. The additional `Enabled` codec stores a boolean under an enum-style vector. The proof checks that the encoded keys differ and that the second write preserves the first read. A concrete empty store supports both writes. A second footprint permits the first write and rejects the second, demonstrating rollback of the pair.

Reuse `read_after_other_write` for two persistent codecs, including codecs with different key and value types. Prove distinctness of the encoded keys and provide the successful write result. For a real second endpoint, model its actual binding and prove the link to its generated code before registering a claim. Reads here use the same modeled ledger context without intervening expiry or external writes.
