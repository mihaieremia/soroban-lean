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
1. Classify each endpoint from name/role: privileged (`set_admin`, `set_fee`, `set_oracle`, `upgrade`, `pause`, `mint`, `sweep`, `init`) vs user, then verify body matches.
2. Privileged needs `#[only_owner]`, `#[only_admin]`, `#[only_role(caller, "role")]`, or stored `admin.require_auth()` BEFORE `first_effect_pc`.
3. Checked Address must come from storage (`instance().get(&DataKey::Admin)`), never an unverified argument passed by caller.
4. `#[only_role]` checks role AND authorizes `caller`; `#[has_role]` alone does NOT authorize.
5. Public `initialize` must fail when `DataKey::Admin` already exists; `__constructor` runs once at deploy.
6. Ownership transfer should be two-step (propose + accept with bounded `live_until`); one-step transfer is an open risk.
7. If contract has a pause flag, `#[when_not_paused]` / `require_not_paused` must gate every value-moving endpoint; `#[when_paused]` paths must fail unpaused.
8. `upgrade(wasm_hash)` and `sweep(token, to)` require strongest role; sweep must never touch user balances.
9. Config setters (`set_fee`, `set_fee_bps`) must check upper/lower bounds (`<= 10_000`) before writing storage (`arg_validation`).
10. Renouncing last admin or pending transfer must be explicit.
## Theorem shapes
- `withOnlyOwner_unauthorized_rollback`, `withOnlyOwner_missing_owner_rollback`, `requireAuth_owner_rollback`: wrong caller ⇒ `(.fail .panic, env)`.
- `onlyOwner_ok_owner`, `onlyOwner_ok_requireAuth`, `onlyRole_unauthorized_rejected`, `grantRole_unauthorized_rejected`.
- `withWhenNotPaused_paused_rollback`, `whenNotPaused_fail_of_paused`, `whenNotPaused_requireAuth_owner_rollback`.
- Re-init & transfer: `setOwner_twice_rejected`, `setAdmin_twice_rejected`, `initialize_already`, `twoStep_ownership_transfer_spec`, `acceptTransfer_unauthorized_rollback`.
## Counterexample hypotheses
- Non-admin calls `set_admin(attacker)` / `upgrade` / `mint(attacker, MAX)`.
- `initialize` called twice, or `set_fee_bps(100_001)` succeeds without upper bound check.
- Paused, user calls ungated withdraw; `#[has_role]` used without `require_auth`.
## Output
- intent: privileged endpoint moving balances gets matching `storage_reconciliation`/`storage_frame`.
- discover/review: each ungated privileged, re-init, or unbounded-fee path is a scenario (flagged where offered, else open issue).
- propose/review: claim omitting guard premise or rollback stays "open".
