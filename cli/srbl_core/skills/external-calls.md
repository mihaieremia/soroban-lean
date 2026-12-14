---
name: external-calls
version: 1
description: Contract calls another contract (token, oracle, strategy, hook, callback) or can be called repeatedly or by a callee within one transaction
stages: [discover, review, propose]
classes: [external-calls, stale-read, reentrancy, oracle-manipulation]
triggers: ["client::new", "::new(&env", invoke_contract, try_invoke, flash, callback, hook, strategy, oracle, price]
links: [aeneas-bridge/SorobanLeanAeneas/CrossContract.lean, aeneas-bridge/SorobanLeanAeneas/HistoryAdapter.lean, SorobanLean/Host/StellarAsset.lean]
---
## Checks
1. List every external call (client method, invoke_contract, token transfer) in each endpoint; mark each as a boundary.
2. For each boundary list locals and storage values read BEFORE it and used or written AFTER it; each is a stale-read suspect.
3. Callee trust: a callee address supplied by the caller runs arbitrary code; one stored at init or by admin is trusted configuration: test what it may do within its approvals, do not assume it is fake.
4. The host rejects re-entry into any contract already on the call stack, so claim no direct re-entrancy; claim that a callee calls OTHER protocol contracts (Pool, Vault, Oracle) that read our half-updated state; this removes one hypothesis, not the stale-read check.
5. Check effects-before-interactions: storage updated before the call that depends on it, or the invariant holds at the boundary.
6. A transaction may invoke our endpoint many times (flash loan, batch, nested tree); state your invariant between two sequential calls made by one attacker contract.
7. A flash-style endpoint must verify repayment against balances read AFTER the callback, not a pre-call snapshot or a callee-reported number.
8. Price, rate or oracle values read in the same transaction as a manipulable balance (spot reserves, share price from balanceOf) are attacker-controlled; ask whether the read can be moved and restored in one tx.
9. A failed or trapping callee aborts the whole tx: check that try_ variants do not leave partial state, and that a callee failure cannot block withdrawals (liveness).
10. Do not trust return values or events of an untrusted callee as proof of effect; reread the balance.
## Theorem shapes
- Post-call write: `next.slot k = f (readAfter call)` not `f (readBefore call)`.
- `Inv s → Inv (callee_step s)` for every state a callee may leave (arbitrary other-contract writes, our slots untouched: storageSetOn_preserves_other_slots).
- `Inv` holds at each boundary, with the pre-call state the call actually sees.
- Transfer effect: sacTransferOn_balance_effect, sacTransferOn_conserves_sum, nestedSacTransfer_balance_effect.
- Sequencing: HistoryAdapter.toAction_run_ok / runTx_toAction_ok compose endpoint calls into one history; state `Inv` over two calls.
- Frame across the call: sacTransferOn_preserves_non_sac_slots, nestedSacTransfer_preserves_other_token.
## Counterexample hypotheses
- Callee between read and write sets balance/allowance/price so the stale local overwrites its change.
- Callee calls a sibling contract that reads our not-yet-written total.
- Attacker contract calls our endpoint twice in sequence around its own token move.
- Oracle price read after a same-tx swap or donation moved the reserve.
- Callee returns Ok without moving funds; we credit the user anyway.
## Output
- discover: a boundary with a stale value → hypothesis form with scenarios naming the call, the stale local and the interleaving.
- review: the same is a scenario (flagged where offered, else open issue); unprovable boundary invariants → open issues.
- propose: keep the post-call read in the claim; ambiguity → null predicate.
