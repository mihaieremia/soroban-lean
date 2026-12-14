---
name: authorization
version: 1
description: Endpoints that debit, move, lock or reassign value or rights keyed by an Address argument or stored Address
stages: [intent, discover, review, propose]
classes: [missing-auth, wrong-auth-address, allowance-bypass]
triggers: [require_auth, transfer_from, burn_from, spender, "from:", allowance]
links: [aeneas-bridge/SorobanLeanAeneas/HostBridge.lean, SorobanLean/Host/StellarAsset.lean, SorobanLean/OpenZeppelin/FungibleToken.lean, aeneas-bridge/SorobanLeanAeneas/CrossContract.lean, aeneas-bridge/SorobanLeanAeneas/SacConservation.lean]
---
## Checks
1. Before reading the body, write the rule: whose value does this endpoint decrease or commit? That Address must authorize.
2. Direct path (no allowance consumed): every debit of `from`/`user`/`owner` needs `from.require_auth()` (or `require_auth_for_args`) on that exact Address, not on `to`, not on a caller-chosen proxy.
3. `to`/recipient never needs to authorize a credit; auth on `to` instead of `from` is a finding.
4. Delegated path (`transfer_from`, `burn_from`, `withdraw_for`): require `spender.require_auth()` AND consume `allowance(from, spender)` by the amount; either alone is a finding.
5. A failed `require_auth` rolls back the whole invocation, so ordering is not a bypass: every success path that writes or moves value calls `require_auth` on the debited Address; flag only paths that succeed without it.
6. Loop over a user-supplied Vec of Addresses that debits each element: each element must authorize, not only the first or the caller.
7. Address read from storage (`DataKey::Owner(id)`) vs argument: the auth target must be the stored owner of the debited key, not an argument that merely claims ownership.
8. Plain `require_auth()` binds all invocation args; only `require_auth_for_args` can under-bind: its args must cover amount and recipient.
9. A contract Address passes `require_auth` when it is the direct invoker. Contract-held funds (`env.current_contract_address()`) leave only on paths gated by the user whose internal balance is debited.
## Theorem shapes
- `endpoint env args = ok (r, env') → LedgerState.authorizeAddress env.ctx env.state from.toStrKey _ = .ok _` (derive via `nestedRequireAuth_elim`, `requireAuth`).
- `authorizeAddress … from … = .error e → runAtomic endpoint env args = (.fail _, env)` (use `runAtomic_fail_rolls_back`; cf. `transfer_unauthorized_rollback`, `transfer_from_requires_spender`).
- Frame: `k ≠ caller → ok → balOf k env' = balOf k env` (cf. `requireAuth_preserves_sacBal`, `requireAuth_preserves_non_nonce_slots_and_events`).
- Delegated: `ok → allowanceOf … from spender env' = allowanceOf … env - amount` (`transferFrom_deducts_allowance_and_conserves_supply`).
## Counterexample hypotheses
- Attacker calls with `from = victim`, signs only as attacker.
- `spender` authorizes but allowance is never read or never decremented.
- Allowance decremented but `spender` never authorizes (anyone spends approvals).
- Vec `[attacker, victim]`: only index 0 or the invoker authorizes.
- Argument `owner` differs from stored owner of position `id`.
- `require_auth_for_args` omits `amount`; the same authorization is used with a larger amount.
## Output
- intent: a debit endpoint gets `storage_frame` excluding exactly the debited and credited Address arguments (same set as the reconciliation).
- discover/review: each realisable bypass is a scenario "condition -> who loses what" (flagged where offered, else open issue).
- propose/review of claims: a claim lacking the auth premise or rollback case is "open" with the missing address named.
