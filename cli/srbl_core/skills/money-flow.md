---
name: money-flow
version: 1
description: Packet moves tokens or keeps balances, reserves or totals; fix the complete map of value in and out, then hold every record to custody.
stages: [intent, discover, review, propose]
classes: [money-flow]
triggers: [transfer, "transfer(", transfer_from, mint, burn, reserve, deposit, withdraw, claim, payout, supply, escrow, treasury, swap, liquidity, collateral, refund, sweep]
links: [docs/MODEL_COVERAGE.md, aeneas-bridge/SorobanLeanAeneas/Custody.lean, aeneas-bridge/SorobanLeanAeneas/CustodySac.lean, aeneas-bridge/SorobanLeanAeneas/SacConservation.lean]
---
## Checks
1. Write the flow table from interface + `llbc_effects` token/storage sites: token, direction, counterparty, amount source, and matching balance record.
2. Endpoints absent from the flow table must not move tokens or mutate balance records.
3. Inflow: `token.transfer(&from, &contract, &amount)` needs `from` auth inside token; `transfer_from` with spender = contract needs `from` auth or credit strictly to `from`.
4. Outflow needs a prior debit ≥ `amount` from recipient's own non-negative record; zero/negative `amount` must fail pre-effect.
5. Recipient must be the debited party unless authorized; `token` must match stored token allowlist.
6. Record (`storage().get(&key)`) and custody (`token.balance(&current_contract_address())`) differ: keep `Σ user records + fees + reserves ≤ custody`.
7. Each per-user write must have matching total write (`total_supply`, `total_debt`) with exact same sign and rounding bias.
8. Across contracts, value leaving A must arrive in B or user in the same call without unmodeled loss.
9. Sweep, rescue and fee paths must cap what they take below user-owned records; Stellar SAC clawback/deauth decreases custody externally.
## Theorem shapes
- `TracksCustody rec bal pool t s s'` via `tracksCustody_iff_of_trace`: `rec s' t - rec s t = custodyDelta (Step.moves steps) t pool`.
- Histories: `reconciled_preserved`, `covered_preserved`, `TracksCustody.trans`.
- Token call = `Move ⟨token, src, dst, amount⟩`: `sacTransferOn_moveEffect`, `sacTransferFromOn_moveEffect`, `ozTransfer_moveEffect`, `ozTransferFrom_moveEffect`.
- Conservation: `sacTransfer_conserves_sum`, `tokenTransferFrom_contract_conserves_sum`, `sacTransfer_contract_amt_le`.
- Aliasing: `Move.delta_self`, `custodyDelta_swap_aliased`, `staleSwapUpdate_breaks_tracking`, `swapStale_not_tracking`, `swapFresh_tracks`.
## Counterexample hypotheses
- Swap with `token_in == token_out`, a=100, b=40: stale write moves record -40, custody +60.
- `from == env.current_contract_address()`: custody +0, record +`amount`; or `amount = -1`.
- Gross credited while fee paid out; `withdraw(to=attacker)` debiting `user`; `claim` twice.
- Token B deposited and credited in Token A record; user write without total write.
## Output
- discover: one scenario per broken row of the flow table with tokens, parties and amounts.
- review: record delta ≠ custody delta, missing auth, wrong rounding, or negative amount → scenario; unresolved token/callee → open.
- intent: per balance map one `storage_reconciliation` with credited (+1) and debited (-1) Address args, plus `storage_frame`.
