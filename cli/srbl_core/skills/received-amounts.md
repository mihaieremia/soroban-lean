---
name: received-amounts
version: 1
description: Packet credits a user after pulling tokens, or derives accounting from the contract's own token balance; credit what arrived, not what was requested.
stages: [intent, discover, review, propose]
classes: [received-amounts]
triggers: ["transfer(", "balance(", deposit, received, donat, total_assets, fee_on, rebas, clawback]
links: [docs/verification/CUSTODY_DRAFTS.md, aeneas-bridge/SorobanLeanAeneas/Custody.lean, aeneas-bridge/SorobanLeanAeneas/CustodySac.lean, aeneas-bridge/SorobanLeanAeneas/SacConservation.lean, SorobanLean/Host/StellarAsset.lean]
---
## Checks
1. First decide the token model, not only its source: an Address stored at init is fixed but of unknown model unless the packet proves it is the standard asset. A caller-supplied token: see entrypoint-arguments.
2. Credit `balance_after - balance_before` of `env.current_contract_address()` around the pull, never the nominal `amount`, unless the token provably moves exactly `amount` or an equal debit of another record happens in the same call (internal ledger transfer).
3. A record credited with no `transfer`/`transfer_from` into the contract in the same call is free value.
4. Approved is not sent: `approve` or an allowance read proves nothing arrived; only a completed `transfer_from(&spender, &from, &contract, &amount)` does.
5. `transfer_from` pulls from `from`: credit `from` or a beneficiary it authorized, never the caller.
6. Fee-on-transfer: received < `amount`; nominal credit makes `Σ records > custody` and the last withdrawer is unpaid.
7. Rebasing: custody changes between calls only; open unless the code credits nominally. State who owns a positive rebase and who absorbs a negative one.
8. `total_assets = token.balance(&contract)` lets anyone move the price by a direct transfer. Require an internal record or bound the effect of a donation D (zero-share mints: see rounding).
9. `balance - recorded` paid out as surplus (`skim`, `sweep`): who may take it; is an in-flight deposit counted?
10. Outbound: the record debit is never less than the custody lost, even when the recipient receives less.
## Theorem shapes
- Exact move, standard token only: `sacTransferOn_moveEffect`, `sacTransferFromOn_moveEffect`, `sacTransfer_contract_exact_effect`; assumed for any other token.
- Balance read is custody and changes nothing: `sacBalanceOn_spec`, `tokenBalance_reads_contract_val`, `balance_preserves_valueAt`.
- Credit ≤ received: `rec s' t - rec s t ≤ bal s' t pool - bal s t pool` gives `covered_preserved` (survives donations).
- Delta credit: `rec s' t - rec s t = bal s' t pool - bal s t pool` is `TracksCustody`, with no `MoveEffect` hypothesis; then `reconciled_preserved`.
- Donation independence `price (bal + D) = price bal`; fee token `received = amount - fee` (no library lemma yet).
## Counterexample hypotheses
- Token takes 1%: `deposit(amount=100)` receives 99, credits 100; two users: 200 recorded, 198 held.
- Direct transfer of 10_000 to an empty Vault moves the share price before the next deposit reads `token.balance`.
- Attacker calls `deposit(from=victim, amount=allowance)`; the credit is keyed on the caller.
- Ignored `try_transfer` error or zero pull that still writes the record; `from == env.current_contract_address()` (delta 0, credit `amount`).
- Negative rebase of 10%: records 100, custody 90. Donation D = 1 just before a swap or reward snapshot reading `token.balance`.
## Output
- discover: scenario per nominal credit, balance-derived formula or unauthorized pull, with amounts and record versus custody.
- review: nominal credit with unproven token model → scenario with the fee case in numbers (flagged where offered, else open issue); delta credit → no finding on this axis.
- intent: for endpoints that pull an external token: a `storage_reconciliation` on the nominal argument only when the interface fixes a standard token; else omit the endpoint.
