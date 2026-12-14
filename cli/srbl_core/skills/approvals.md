---
name: approvals
version: 1
description: Endpoints where this contract approves a spender on tokens it holds, or reads and relies on an allowance
stages: [discover, review, propose]
classes: [residual-allowance, unbounded-approval, untrusted-spender]
triggers: [approve, allowance, expiration_ledger, live_until, "approve("]
links: [SorobanLean/Host/StellarAsset.lean, aeneas-bridge/SorobanLeanAeneas/CrossContract.lean, aeneas-bridge/SorobanLeanAeneas/HostBridge.lean, SorobanLean/OpenZeppelin/FungibleToken.lean]
---
## Checks
1. Rule before reading: after the endpoint returns, the contract's allowance to every spender equals its pre-call value (normally 0).
2. `token.approve(&env.current_contract_address(), &spender, &amount, &expiration_ledger)`: `amount` must equal what the following call needs, not `i128::MAX` nor the full contract balance.
3. Consumption by an external callee is never assumed: unless the code re-approves 0 or re-reads the allowance, the unspent remainder is a scenario.
4. `expiration_ledger` must be `env.ledger().sequence()` plus a small constant, not a caller argument and not the maximum TTL.
5. `spender` must be a stored, trusted contract; a caller-supplied `spender` (router, adapter, pool) can pull approved funds later.
6. Approve-then-call: until the revoke the callee, or anything it calls, can pull up to the full approved amount to any address.
7. An approval set on one branch must be revoked on every success branch, including early returns.
8. Approvals keyed by the contract cover pooled user funds: one residual approval exposes all users (see money-flow for accounting).
9. Repeated endpoint calls must not accumulate allowance (approve overwrites in SAC; custom tokens may add).
10. Inbound use of a user's allowance: see authorization.
## Theorem shapes
- Residual-free: `ep env a = ok (_, env') → post = 0 ∨ post = pre`, `post ≤ pre`, with `post = allowanceOf tok time env'.store this spender`; allowance after is 0 or its pre-call value, whichever is lower. `allowanceOf` is the OZ token model; for SAC cite `StellarAsset.allowance_effect`, `approve_effect`.
- Compose `nestedSacApprove_elim`, `nestedSacTransferFrom_elim`, `nestedSacAllowance_elim` (no library lemma yet).
- Host facts: `transfer_from_effect`, `transfer_from_requires_spender`.
- Bounded grant: `nestedSacApprove … this spender amt live` with `amt ≤ needed ∧ live ≤ ctx.time.sequence + K`.
- Expiry: `expired_allowance_zero_and_blocks_positive_spend`, `allowanceDataOf_pos_live`.
- Other-token frame: `nestedSacTransferFrom_preserves_other_token`.
## Counterexample hypotheses
- Spender pulls less than approved; remainder stays live until expiration.
- Spender is attacker-supplied; it calls `transfer_from(this, attacker, approved)` after return.
- Approve `i128::MAX` once "for gas"; later any path lets spender drain.
- External call panics are caught by `try_` variant and revoke is skipped.
- Expiration from a user argument up to seq + max TTL.
## Output
- discover/review: each residual or over-broad approval is a scenario "condition -> spender can pull X from contract" (flagged where offered, else open issue).
- propose/review: a claim that omits the post-call allowance state is "open".
