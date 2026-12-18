---
name: approvals
version: 1
description: Endpoints where this contract approves a spender on tokens it holds, or reads and relies on an allowance
stages: [discover, review, propose]
classes: [residual-allowance, unbounded-approval, untrusted-spender]
triggers: [approve, allowance, expiration_ledger, live_until, "approve(", spend_limit]
links: [SorobanLean/Host/StellarAsset.lean, aeneas-bridge/SorobanLeanAeneas/CrossContract.lean, aeneas-bridge/SorobanLeanAeneas/HostBridge.lean, SorobanLean/OpenZeppelin/FungibleToken.lean]
---
## Checks
1. Rule before reading: after the endpoint returns, contract allowance to every spender equals its pre-call value (normally 0).
2. `token.approve(&env.current_contract_address(), &spender, &amount, &expiration_ledger)`: `amount` must equal exact call need (not `i128::MAX` or full balance) and be validated before `first_effect_pc`.
3. Consumption by an external callee is never assumed: unless code re-approves 0 or re-reads allowance, unspent remainder is a scenario.
4. `expiration_ledger` must be `env.ledger().sequence()` plus a bounded constant, not an unbounded caller argument or max TTL.
5. `spender` must equal a stored, trusted contract; caller-supplied `spender` can drain approved funds later.
6. Approve-then-call: until revoked, the callee or its nested callees can pull up to the approved amount.
7. An approval granted on one branch must be revoked on every success path, including early returns and `try_invoke_contract` conversion/err paths.
8. Approvals keyed by the contract cover pooled user funds: one residual approval exposes all users.
9. Repeated calls must not accumulate allowance (SAC overwrites; custom tokens may add).
## Theorem shapes
- Residual-free: `ep env a = ok (_, env') → post = 0 ∨ post = pre`, `post ≤ pre`, with `post = allowanceOf tok time env'.store this spender` (`StellarAsset.allowance_effect`, `approve_effect`).
- Compose `nestedSacApprove_elim`, `nestedSacTransferFrom_elim`, `nestedSacAllowance_elim`.
- Host facts: `transfer_from_effect`, `transfer_from_requires_spender`.
- Bounded grant: `nestedSacApprove … this spender amt live` with `amt ≤ needed ∧ live ≤ ctx.time.sequence + K`.
- Expiry & frame: `expired_allowance_zero_and_blocks_positive_spend`, `allowanceDataOf_pos_live`, `nestedSacTransferFrom_preserves_other_token`.
## Counterexample hypotheses
- Spender pulls less than approved; remainder stays live until expiration.
- Spender is attacker-supplied; it calls `transfer_from(this, attacker, approved)` after return.
- Approve `i128::MAX` once; later path lets spender drain; `try_invoke_contract` skips revoke.
- Expiration from unvalidated user argument up to seq + max TTL.
## Output
- discover/review: each residual or over-broad approval is a scenario "condition -> spender can pull X from contract" (flagged where offered, else open issue).
- propose/review: a claim omitting post-call allowance state stays "open".
