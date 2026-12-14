---
name: privileged-access
version: 1
description: Admin, owner, role, pause, upgrade, init, fee, oracle, mint and rescue endpoints that change configuration or create or release value
stages: [intent, discover, review, propose]
classes: [missing-privilege-check, reinitialization, ownership-transfer, pause-coverage]
triggers: [admin, only_owner, only_role, only_admin, when_not_paused, when_paused, set_admin, set_fee, fee_bps, upgrade, pause, initialize, __constructor, renounce, accept_, has_role, "wasm", sweep, rescue, set_oracle]
links: [aeneas-bridge/SorobanLeanAeneas/OzGuards.lean, SorobanLean/OpenZeppelin/Ownable.lean, SorobanLean/OpenZeppelin/AccessControl.lean, SorobanLean/OpenZeppelin/Pausable.lean, SorobanLean/OpenZeppelin/RoleTransfer.lean, SorobanLean/Host/StellarAsset.lean]
---
## Checks
1. From the name alone classify each endpoint: privileged (set_admin, set_fee, set_oracle, upgrade, pause, unpause, mint, sweep, rescue, init) or user. Then verify the body matches the class.
2. Privileged needs `#[only_owner]`, `#[only_admin]`, `#[only_role(caller, "role")]`, `let admin: Address = env.storage().instance().get(&DataKey::Admin).unwrap(); admin.require_auth();`, or a helper that does this (read it), before any write.
3. The checked Address must come from storage; `admin: Address` taken as an argument and only `admin.require_auth()`-ed is anyone-can-call.
4. `#[only_role]` checks membership AND authorizes `caller`; `#[has_role]` alone does not authorize, so anyone passes `caller = admin`.
5. A public `initialize` must fail when `DataKey::Admin` exists, else re-init steals admin; if anyone can call it first after deploy it is front-runnable. `__constructor` runs once at deploy and needs no such guard.
6. Ownership/admin change should be two-step (propose, then `accept` authorized by the new address, with a bounded live-until ledger); one-step transfer is an open issue (a typo or unchecked Address loses ownership).
7. If the contract has a pause flag, `#[when_not_paused]` (or a `paused` check) must gate every value-moving endpoint: deposit, withdraw, transfer, swap, borrow, liquidate, claim. List any ungated one; `#[when_paused]` paths must not be callable unpaused.
8. `upgrade(wasm_hash)` and `sweep(token, to)` need the strongest role; sweep must not reach user-owned balances (see money-flow).
9. Setters (`set_fee`, `set_rate`) must bound the new value; unbounded fee is an admin-drain path.
10. Renounce with a pending transfer, or renouncing the last admin, must be explicit and intended.
## Theorem shapes
- `withOnlyOwner_unauthorized_rollback`, `withOnlyOwner_missing_owner_rollback`, `requireAuth_owner_rollback`: wrong caller ⇒ `(.fail .panic, env)`.
- `onlyOwner_ok_owner`, `onlyOwner_ok_requireAuth`: success ⇒ stored owner authorized.
- `onlyRole_unauthorized_rejected`, `onlyRole_missing_role_rejected`, `grantRole_unauthorized_rejected`.
- `withWhenNotPaused_paused_rollback`, `whenNotPaused_fail_of_paused`, `whenNotPaused_requireAuth_owner_rollback`.
- Re-init: `setOwner_twice_rejected`, `setAdmin_twice_rejected`, `initialize_already`.
- Two-step: `twoStep_ownership_transfer_spec`, `acceptTransfer_unauthorized_rollback`, `transferRole_rejects_excessive_deadline`.
- Pause coverage per endpoint: `paused = true → runAtomic ep env a = (.fail _, env)`.
## Counterexample hypotheses
- Non-admin calls `set_admin(attacker)` / `upgrade` / `mint(attacker, MAX)`.
- `initialize` called a second time, or first by attacker after deploy.
- Admin passed as argument equal to caller.
- Paused, user calls an ungated withdraw or claim.
- Pending owner never accepts; old owner renounces; contract ownerless.
## Output
- intent: a privileged endpoint that moves balances gets the same reconciliation/frame as money-flow; otherwise omit.
- discover/review: each ungated privileged or value-moving path is a scenario naming the endpoint and caller (flagged where offered, else open issue).
- propose/review: a claim omitting the guard premise or rollback is "open".
