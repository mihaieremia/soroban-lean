---
name: external-calls
version: 1
description: Contract calls another contract (token, oracle, strategy, hook, callback) or can be called repeatedly or by a callee within one transaction
stages: [discover, review, propose]
classes: [external-calls, stale-read, reentrancy, oracle-manipulation]
triggers: ["client::new", "::new(&env", invoke_contract, try_invoke_contract, flash, callback, hook, strategy, oracle, price]
links: [aeneas-bridge/SorobanLeanAeneas/CrossContract.lean, aeneas-bridge/SorobanLeanAeneas/HistoryAdapter.lean, SorobanLean/Host/StellarAsset.lean]
---
## Checks
1. List every external call (`XClient`, `invoke_contract`, `try_invoke_contract`, token transfer) as a cross-contract boundary with its `pc`.
2. For each boundary list locals and storage values read BEFORE it and used or written AFTER it; each is a stale-read suspect.
3. For `try_invoke_contract`, analyze ALL nested arms `Result<Result<T, ConversionError>, Result<E, InvokeError>>` (`Ok(Ok(val))`, `Ok(Err(conv))`, `Err(Ok(contract_err))`, `Err(Err(host_err))`): ensure no partial storage write leaks on conversion/contract errors.
4. Callee trust: caller-supplied callee runs arbitrary code; admin/init callee is trusted config: verify approvals and state at the boundary.
5. Host rejects direct re-entry, so focus on cross-contract re-entrancy where callee queries another protocol contract reading half-updated state.
6. Check effects-before-interactions AND input checks before first external call (`first_effect_pc`).
7. Flash/callback endpoints must verify repayment against balances read AFTER the callback.
8. Spot prices/reserves manipulated within the same tx must not trust unguarded spot `balanceOf`.
9. Do not trust return values or events of untrusted callees without re-reading state.
## Theorem shapes
- Post-call write: `next.slot k = f (readAfter call)` not `f (readBefore call)`.
- `Inv s → Inv (callee_step s)` across arbitrary other-contract writes (`storageSetOn_preserves_other_slots`).
- Error arms of `try_invoke_contract`: conversion/invoke error keeps storage invariant (`runAtomic_fail_rolls_back` or explicit rollback check).
- Transfer & sequencing: `sacTransferOn_balance_effect`, `sacTransferOn_conserves_sum`, `HistoryAdapter.toAction_run_ok`, `runTx_toAction_ok`.
## Counterexample hypotheses
- Callee between read and write mutates balance/allowance/price so stale local overwrites it.
- `try_invoke_contract` returns `Ok(Err(ConversionError))` or `Err(Ok(_))` after partial storage mutation.
- Attacker invokes endpoint twice around its own token move; oracle price manipulated mid-tx.
## Output
- discover: boundary with stale value or unhandled `try_invoke_contract` error arm → hypothesis with scenarios.
- review: same as scenario (flagged where offered, else open issue); unprovable boundary invariants → open.
- propose: preserve post-call read and explicit error-arm handling; ambiguity → null predicate.
