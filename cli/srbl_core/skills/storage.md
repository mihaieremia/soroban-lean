---
name: storage
version: 1
description: Contract reads and writes persistent, instance or temporary storage or Map values keyed by Address or DataKey
stages: [intent, discover, review, propose]
classes: [storage, lost-update, key-aliasing, frame-condition, ttl, storage-type]
triggers: ["storage()", ".set(", ".get(", ".has(", "map<", ".persistent()", ".temporary()", ".instance()", extend_ttl, datakey]
links: [aeneas-bridge/SorobanLeanAeneas/CrossContract.lean, aeneas-bridge/SorobanLeanAeneas/ResultLemmas.lean, SorobanLean/Host/StellarAsset.lean]
---
## Checks
1. For each write ask: does the stored value equal the intended post value for THAT key, with every operand read at the latest point?
2. Read-read-write-write: two get() before two set() on keys that can alias (two Address arguments equal, credit_to == debit_from) loses the first update; require the second read after the first write or an explicit a != b guard.
3. Aliasing over arguments: for every pair of key-typed arguments (and key derived from them) state the a = b case and recompute the post state.
4. Different DataKey variants or tuples that serialize to one slot, or a key built from unvalidated user bytes colliding with an admin key.
5. Frame: every key not named by the endpoint is unchanged; a Map rewritten whole (get map, set map) must preserve all other entries.
6. Storage type: only TEMPORARY entries vanish on expiry and read as missing; archived persistent or instance entries make the call fail until restored (liveness → open, not a reset to 0). Balances, allowances and totals in temporary storage are lost; per-user growth in instance storage bloats it.
7. TTL: every written or read-then-trusted persistent entry needs extend_ttl; without it the call fails once archived (open), a temporary entry silently resets.
8. `get(..).unwrap_or(0)` on a missing key: is 0 a safe default for a balance, a price, a limit or a flag (0 limit = unlimited, 0 price = free)? Distinguish never-set from expired temporary.
9. A write skipped on a branch (early return, zero amount) while a dependent counter was written: total and per-key must stay in sync.
10. Remove vs set(0): stale zero entries versus entries that vanish while a sibling index still lists them.
## Theorem shapes
- `storage_reconciliation` per key k: `post k = pre k + Σ sign·amount over sites with key = k`, including the alias case a = b.
- `storage_frame` excluding the key arguments: `k ≠ v_a → k ≠ v_b → post k = pre k`.
- Readback: `get (set s k v) k = some v` (storageGetOn_after_setOn, storageSetOn_writes_value, nestedStorageSet_writes_value).
- Other slot: storageGetOn_after_setOn_other, storageSetOn_preserves_other_slots, storageRemoveOn_clears_slot.
- Missing key: storageGetOn_empty_slot, storageGetOn_eq_none_of_slot_none; default on none (no library lemma yet for TTL expiry).
- Totals: `total post = Σ balances post`.
## Counterexample hypotheses
- credit_to = debit_from with distinct amounts (stale read drops the credit or the debit).
- Both keys absent, then one present; key equal to the contract or admin address.
- Temporary entry expired between two calls, then read through unwrap_or(0).
- Map with one other entry; check it survives.
## Output
- discover: a violated per-key equation or frame → hypothesis form with scenarios giving the alias pattern and pre/post values.
- review: the same is a scenario (flagged where offered, else open issue); unproved storage obligations → open issues.
- intent: per-key `storage_reconciliation` and `storage_frame` only for keys the interface names.
- propose: keep the alias case in the claim; ambiguity → null predicate.
