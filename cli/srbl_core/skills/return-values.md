---
name: return-values
version: 1
description: Endpoint or helper returns a value (shares, amount, balance, Result, Option) or ignores the return of a callee
stages: [discover, review, propose]
classes: [return-values, unchecked-result, misreported-amount]
triggers: ["->i128", "->u", "->(", "->result", "->option", "->bool", "->vec", try_, try_invoke_contract, returns]
links: [aeneas-bridge/SorobanLeanAeneas/ResultLemmas.lean, aeneas-bridge/SorobanLeanAeneas/CrossContract.lean, SorobanLean/Host/StellarAsset.lean]
---
## Checks
1. Write the documented meaning of the return (shares minted, assets paid, new balance, delta) before reading body; verify returned value matches.
2. Pre vs post: verify code returns post-update value rather than stale pre-update read when callers expect post.
3. Delta vs absolute: confirm returned value is delta vs total balance as documented.
4. Shares vs assets: units must match signature and ABI doc.
5. Returned amount equals request despite fee/cap/partial fill: recompute from balance delta.
6. `Ok(())` or `Some`/`true` on no-op path where nothing changed: nonzero reported amount must imply matching state change.
7. Ignored Results: check unused return of token call, `checked_*`, `try_*`, or `let _ =` / `.ok()` swallowing failure.
8. `try_invoke_contract` nested `Result<Result<T, ConversionError>, Result<E, InvokeError>>`: inspect all 4 outcome arms (`external_ok`, conversion error, contract error, host error) so no swallowed error keeps partial storage state.
9. Helpers: confirm internal callers consume returned `Result`/`Option` according to contract.
## Theorem shapes
- State-changing endpoint: `ok r → r` equals documented delta (`post.balance k - pre.balance k`), nonzero iff storage delta nonzero.
- Result & `try_invoke_contract` plumbing: `bind_eq_ok`, `result_bind_ok`, `spec_imp_eq_ok`, `i128_sub_eq_ok`, `i128_add_eq_ok`.
- Token effect vs returned amount: `sacTransferOn_balance_effect`, `nestedSacTransfer_balance_effect`, `StellarAsset.transfer_effect`.
## Counterexample hypotheses
- Amount 0, amount above cap, fee-on-transfer token, balance at limit, first deposit / last withdrawal.
- Callee returning `Ok(Err(ConversionError))` or `Err(Ok(InvokeError))` swallowed by caller, keeping stale write.
- Helper `Result` discarded by `.ok()` or `unwrap_or(0)` hiding arithmetic overflow.
## Output
- discover: return mismatching state change or swallowed `try_invoke_contract` error → hypothesis with scenarios.
- review: same as scenario (flagged where offered, else open issue); unprovable return relations → open.
- propose: state exact return relation over `Result`; ambiguity → null predicate.
