---
name: money-flow
version: 1
description: Packet moves tokens or keeps balances, reserves or totals; fix the complete map of value in and out, then hold every record to custody.
stages: [intent, discover, review, propose]
classes: [money-flow]
triggers: [transfer, "transfer(", transfer_from, mint, burn, reserve, deposit, withdraw, claim, payout, supply, escrow, treasury, swap, liquidity, collateral, refund, sweep]
links: [docs/verification/CUSTODY_DRAFTS.md, aeneas-bridge/SorobanLeanAeneas/Custody.lean, aeneas-bridge/SorobanLeanAeneas/CustodySac.lean, aeneas-bridge/SorobanLeanAeneas/SacConservation.lean]
---
## Checks
1. First write the flow table from the interface: per endpoint, each token, direction, counterparty, amount source and the record that must move with it.
2. An endpoint absent from the table moves no tokens and changes no balance record; a `transfer` there is a finding.
3. Inflow: `token.transfer(&from, &contract, &amount)` already requires `from`'s auth inside the token; the dangerous pull is `transfer_from` with spender = this contract: then `from` must authorize or the credit must go to `from`. Credit the same token and amount.
4. Outflow needs a prior debit of at least that amount from the recipient's own record, which must not go negative.
5. The recipient is the debited party, not a free `to` argument, unless that party authorized it.
6. `token` comes from storage or is checked against it; a caller-chosen token credited to another token's record mints value.
7. Record (`env.storage().persistent().get(&key)`) and custody (`token.balance(&env.current_contract_address())`) differ: say which each formula reads.
8. Per token: `Σ user records + fees + reserves ≤ custody` after every call; any surplus has a named owner.
9. Each per-user write has the matching total write (`total_supply`, `total_debt`): same sign, amount and call.
10. Across contracts, value leaving A arrives in B or at a user in the same call.
11. Sweep, rescue and fee-recipient paths are outflows: state the cap on what they can take from user records.
12. Stellar custody loss: SAC issuer clawback or deauthorization decreases custody with no call (SAC is never fee-on-transfer); who absorbs it?
## Theorem shapes
- `TracksCustody rec bal pool t s s'` via `tracksCustody_iff_of_trace`: `rec s' t - rec s t = custodyDelta (Step.moves steps) t pool`.
- Histories: `reconciled_preserved` (record = custody), `covered_preserved` (record ≤ custody), `TracksCustody.trans`.
- Token call = `Move ⟨token, src, dst, amount⟩`: `sacTransferOn_moveEffect`, `sacTransferFromOn_moveEffect`, `ozTransfer_moveEffect`, `ozTransferFrom_moveEffect`; record writes `storageSetOn_frame`.
- Conservation over `sumBalances`: `sacTransfer_conserves_sum`, `tokenTransferFrom_contract_conserves_sum`; sender bound `sacTransfer_contract_amt_le`.
- Aliasing: `Move.delta_self`, `custodyDelta_swap_aliased`, `staleSwapUpdate_breaks_tracking`, `swapStale_not_tracking`; sound: `swapFresh_tracks`.
- `total = Σ entries`; cross-contract `out A = in B` (no library lemma yet).
## Counterexample hypotheses
- Swap with `token_in == token_out`, a=100, b=40: stale write moves the record -40, custody +60.
- `from == env.current_contract_address()`: custody +0, record +`amount`.
- Gross credited while a fee is paid out: record +100, custody +97. Debit on one of two exit paths only.
- `withdraw(to=attacker)` debiting `user`; `claim` twice; full-record withdraw when custody is lower.
- Issuer claws back 10 of custody 100: records still sum to 100, the last withdrawer is unpaid.
- Token B deposited and credited in the Token A record; total written but the user entry not, or the reverse.
## Output
- discover: one scenario per broken row of the flow table with tokens, parties and amounts.
- review: record delta ≠ custody delta under any aliasing, unauthorized inflow source, free recipient, unpaired total write → scenario (flagged where offered, else open issue); unresolved token or callee → open.
- intent: per balance map one `storage_reconciliation` with every credited (+1) and debited (-1) Address argument, plus a `storage_frame` excluding exactly those.
