---
name: return-values
version: 1
description: Endpoint or helper returns a value (shares, amount, balance, Result, Option) or ignores the return of a callee
stages: [discover, review, propose]
classes: [return-values, unchecked-result, misreported-amount]
triggers: ["->i128", "->u", "->(", "->result", "->option", "->bool", "->vec", try_, returns]
links: [aeneas-bridge/SorobanLeanAeneas/ResultLemmas.lean, aeneas-bridge/SorobanLeanAeneas/CrossContract.lean, SorobanLean/Host/StellarAsset.lean]
---
## Checks
1. Write the documented meaning of the return in one line (shares minted, assets paid, new balance, delta, old value) before reading the body; then check the body returns exactly that.
2. Pre vs post: does it return the value read before the update when callers expect the value after (or the reverse)?
3. Delta vs absolute: returned balance where the name or caller uses an amount, or the reverse.
4. Shares vs assets: a deposit returning assets in, a withdraw returning shares burned; units must match the signature name.
5. Returned amount equals the argument although the transfer moved less (fee, cap, clamp, partial fill): recompute from the balance difference (see received-amounts for the credit side).
6. `Ok(())` or `Some`/`true` on a path where nothing changed (zero amount, early exit, swallowed error): a reported nonzero amount implies the matching state change.
7. Branches returning different units or different variable (min vs requested) for the same output.
8. Ignored Results: unused return of a token call, `checked_*`, `try_` call, or a helper Result; `let _ =` and `.ok()` hide failure (`unwrap_or` defaults: see storage).
9. `try_` call whose Err or Ok(Err) is mapped to success; check what state the failed branch kept.
10. Callers inside the contract: does every caller use the return as its callee's contract says?
## Theorem shapes
- State-changing endpoint: `ok r → r` equals the documented delta of post vs pre (`r = post.balance k - pre.balance k`, `= shares_minted`, `= assets_out`); a reported nonzero amount implies the matching state change.
- Result plumbing: bind_eq_ok, result_bind_ok, spec_imp_eq_ok; i128_sub_eq_ok, i128_add_eq_ok for the arithmetic of the returned expression.
- Token effect to compare with the returned amount: sacTransferOn_balance_effect, nestedSacTransfer_balance_effect; `StellarAsset.transfer_effect`.
- Failure path of a custom token: no library lemma yet.
## Counterexample hypotheses
- Amount 0, amount above cap, fee-on-transfer token, balance exactly at limit.
- First deposit (empty pool) and last withdrawal.
- Pool where the transfer moved less than requested.
- Callee returning Err swallowed by `.ok()`.
## Output
- discover: a return that mismatches the state change → hypothesis form with scenarios naming the endpoint, returned expression and true delta.
- review: the same is a scenario (flagged where offered, else open issue); unprovable return relations → open issues.
- propose: state the return relation as documented; ambiguity → null predicate.
