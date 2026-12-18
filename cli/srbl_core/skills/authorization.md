---
name: authorization
version: 1
description: Endpoints that debit, move, lock or reassign value or rights keyed by an Address argument or stored Address
stages: [intent, discover, review, propose]
classes: [missing-auth, wrong-auth-address, allowance-bypass]
triggers: [require_auth, require_auth_for_args, transfer_from, burn_from, spender, "from:", allowance]
links: [aeneas-bridge/SorobanLeanAeneas/HostBridge.lean, SorobanLean/Host/StellarAsset.lean, SorobanLean/OpenZeppelin/FungibleToken.lean, aeneas-bridge/SorobanLeanAeneas/CrossContract.lean, aeneas-bridge/SorobanLeanAeneas/SacConservation.lean]
---
## Checks
1. Before reading the body, write the rule: whose value does this endpoint decrease or commit? That Address must authorize before `first_effect_pc` (`before_first_effect`).
2. Direct path: every debit of `from`/`user`/`owner` needs `from.require_auth()` or `require_auth_for_args` on that exact Address, not on `to` or a caller proxy.
3. `to`/recipient never needs to authorize a credit; auth on `to` instead of `from` is a finding.
4. Delegated path (`transfer_from`, `burn_from`): require `spender.require_auth()` AND consume `allowance(from, spender)` by exact amount.
5. Note auth ordering vs input checks (`pre_auth` vs `post_auth_pre_effect` vs `post_effect_late`): every success path moving value must run `require_auth` on the debited Address and validate inputs before effects.
6. Loop over a Vec of Addresses that debits each element: each element must authorize, not only index 0 or the invoker.
7. Address read from storage (`DataKey::Owner(id)`) vs argument: auth target must be stored owner of the debited key.
8. Plain `require_auth()` binds all invocation args; `require_auth_for_args` must cover amount, token, and recipient.
9. Contract-held funds (`env.current_contract_address()`) leave only on paths gated by the authorized owner of that internal record.
## Theorem shapes
- `endpoint env args = ok (r, env') → LedgerState.authorizeAddress env.ctx env.state from.toStrKey _ = .ok _` (`nestedRequireAuth_elim`, `requireAuth`).
- `authorizeAddress … from … = .error e → runAtomic endpoint env args = (.fail _, env)` (`runAtomic_fail_rolls_back`, `transfer_unauthorized_rollback`).
- Frame: `k ≠ caller → ok → balOf k env' = balOf k env` (`requireAuth_preserves_sacBal`, `requireAuth_preserves_non_nonce_slots_and_events`).
- Delegated: `ok → allowanceOf … from spender env' = allowanceOf … env - amount` (`transferFrom_deducts_allowance_and_conserves_supply`).
## Counterexample hypotheses
- Attacker calls with `from = victim`, signs only as attacker; or `require_auth` after external call.
- `spender` authorizes but allowance never decremented, or allowance decremented without `spender.require_auth()`.
- Vec `[attacker, victim]`: only index 0 authorizes; `owner` arg differs from stored owner.
- `require_auth_for_args` omits `amount`; authorization replayed for larger amount.
## Output
- intent: debit endpoints get `storage_frame` excluding debited and credited Address arguments.
- discover/review: each realisable bypass is a scenario "condition -> who loses what" (flagged where offered, else open issue).
- propose/review: claim lacking auth premise or rollback stays "open".
