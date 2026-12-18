---
name: received-amounts
version: 1
description: Packet credits a user after pulling tokens, or derives accounting from the contract's own token balance; credit what arrived, not what was requested.
stages: [intent, discover, review, propose]
classes: [received-amounts]
triggers: ["transfer(", "balance(", deposit, received, donat, total_assets, fee_on, rebas, clawback]
links: [docs/MODEL_COVERAGE.md, aeneas-bridge/SorobanLeanAeneas/Custody.lean, aeneas-bridge/SorobanLeanAeneas/CustodySac.lean, aeneas-bridge/SorobanLeanAeneas/SacConservation.lean, SorobanLean/Host/StellarAsset.lean]
---
## Checks
1. Decide token model first: init-stored Address is unknown unless proved standard asset; caller-supplied token needs allowlist check before `first_effect_pc`.
2. Credit `balance_after - balance_before` of `env.current_contract_address()` around the pull, never nominal `amount`, unless token provably moves exact `amount`.
3. A record credited with no inbound `transfer`/`transfer_from` in the same call is free value; zero/negative `amount` must fail.
4. `approve` or allowance read proves nothing arrived; only completed `transfer`/`transfer_from` moves tokens.
5. `transfer_from` pulls from `from`: credit `from` or its authorized beneficiary, never caller.
6. Fee-on-transfer: received < `amount`; nominal credit leaves `Σ records > custody`.
7. Rebasing custody changes stay open unless nominally tracked; state who absorbs negative rebase.
8. `total_assets = token.balance(&contract)` is vulnerable to direct donation shifting share price (inflation attack): require virtual/internal tracking or minimum shares bound.
9. `balance - recorded` surplus (`skim`/`sweep`) must exclude in-flight deposits; outbound debit ≥ lost custody.
## Theorem shapes
- Exact move (standard SAC): `sacTransferOn_moveEffect`, `sacTransferFromOn_moveEffect`, `sacTransfer_contract_exact_effect`.
- Balance read: `sacBalanceOn_spec`, `tokenBalance_reads_contract_val`, `balance_preserves_valueAt`.
- Credit ≤ received: `rec s' t - rec s t ≤ bal s' t pool - bal s t pool` (`covered_preserved`, survives donations).
- Delta credit: `rec s' t - rec s t = bal s' t pool - bal s t pool` (`TracksCustody`, `reconciled_preserved`).
## Counterexample hypotheses
- Fee token 1%: `deposit(100)` receives 99, credits 100; two deposits = 200 recorded vs 198 held.
- Direct transfer of `10_000` to empty Vault before first deposit reading `token.balance`.
- `deposit(from=victim, amount=allowance)` credits caller; `try_transfer` error ignored; `from == current_contract_address()`.
## Output
- discover: scenario per nominal credit, donation-sensitive price, or unauthorized pull.
- review: nominal credit on unproven token → scenario; delta credit → clean on this axis.
- intent: endpoints pulling standard token get `storage_reconciliation` on received amount; custom/arbitrary tokens omitted or open.
