---
name: storage
version: 1
description: Contract reads and writes persistent, instance or temporary storage or Map values keyed by Address or DataKey
stages: [intent, discover, review, propose]
classes: [storage, lost-update, key-aliasing, frame-condition, ttl, storage-type]
triggers: ["storage()", ".set(", ".get(", ".has(", "map<", ".persistent()", ".temporary()", ".instance()", extend_ttl, datakey]
links: [aeneas-bridge/SorobanLeanAeneas/DraftBridge.lean, aeneas-bridge/SorobanLeanAeneas/CrossContract.lean, aeneas-bridge/SorobanLeanAeneas/ResultLemmas.lean, SorobanLean/Host/StellarAsset.lean]
---
## Checks
1. For each write ask: does the stored value equal the intended post value for THAT key, with every operand read at the latest point?
2. Read-read-write-write: two get() before two set() on keys that can alias (credit_to == debit_from) loses the first update; require second read after first write or `a != b`.
3. Aliasing over arguments: for every pair of key-typed arguments state the `a = b` case and recompute post state.
4. Storage type checks: Persistent/Instance/Temporary durability (`soroban_sdk::storage::{Persistent,Instance,Temporary}::{get,set,has,remove}`) and TTL extension (`extend_ttl`).
5. Frame: every key not named by the endpoint is unchanged; a Map rewritten whole must preserve all other entries.
6. Temporary entries expire to None; `get(..).unwrap_or(0)` must distinguish never-set from expired entries.
7. Storage proofs MUST bind directly to `Funs.lean` via `DraftBridge.lean` (`bridged_to_extraction`); standalone `Int -> Option Int` shadow proofs stay `ungrounded_shadow_blocked`.
8. Check write order relative to external calls and authorization (`first_effect_pc`, `before_first_effect`).
9. A write skipped on an early return while a dependent counter updated leaves total and per-key out of sync.
10. Remove vs set(0): stale zero entries vs vanished keys while sibling index still references them.
## Theorem shapes
- `storage_reconciliation` per key k over `Funs.lean`: `DraftBridge.guard (fun v => v.m.val = st.m.val + Σ sign·amount) write`.
- `storage_frame` over `Funs.lean`: `DraftBridge.key_guard (fun k => k ≠ v_a ∧ k ≠ v_b) write`.
- Readback: `storageGetOn_after_setOn`, `storageSetOn_writes_value`, `nestedStorageSet_writes_value`, `storageSetOn_preserves_other_slots`, `storageRemoveOn_clears_slot`.
- Totals: `total post = Σ balances post`.
## Counterexample hypotheses
- credit_to = debit_from with distinct amounts (stale read drops the credit or the debit).
- Both keys absent, then one present; key equal to the contract or admin address.
- Temporary entry expired between two calls, then read through unwrap_or(0).
- Map with one other entry; verify frame preservation over `Funs.lean`.
## Output
- discover: a violated per-key equation or frame → hypothesis form with scenarios giving alias pattern and pre/post values.
- review: same in scenarios (flagged where offered, else open issue); ungrounded standalone shadow proofs stay `ungrounded_shadow_blocked`.
- intent: per-key `storage_reconciliation` and `storage_frame` only for keys the interface names.
- propose: bind storage proofs to `Funs.lean` + `DraftBridge.lean`; ambiguity → null predicate.
