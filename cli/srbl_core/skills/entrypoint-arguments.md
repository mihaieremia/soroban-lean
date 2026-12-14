---
name: entrypoint-arguments
version: 1
description: Public endpoint taking amounts, Addresses, token contracts, Vecs, limits or ledger deadlines from the caller; loads on most value-moving endpoints
stages: [intent, discover, review, propose]
classes: [argument-validation, argument-aliasing, untrusted-token]
triggers: [amount, "vec<", deadline, expiration, "token:", "asset:", min_out, max_in, "address"]
links: [SorobanLean/OpenZeppelin/FungibleToken.lean, SorobanLean/Host/StellarAsset.lean, aeneas-bridge/SorobanLeanAeneas/CrossContract.lean, cli/srbl_core/discover_rules.py]
---
## Checks
1. Enumerate every argument and write its admissible domain from name, type and doc before reading the body; any input outside it that succeeds is a finding.
2. `i128` amount: negative must fail; a negative deposit is a withdraw, a negative fee is a payout.
3. Zero amount: must fail, or be proved a no-op (no state, no event, no share mint, no timestamp/epoch reset).
4. Aliased arguments (`from == to`, `token_a == token_b`, the same Address twice, a Vec with duplicates): each must fail or give exactly what the rule yields with the equal values substituted.
5. Any `Address` used in `token::Client::new(&env, &token)` or `XClient::new(&env, &addr)` must equal a stored value (`DataKey::Token`, allowlist map); a caller-chosen contract can lie on `balance`, `transfer` or callbacks.
6. `env.current_contract_address()` passed as `user`, `to`, `from` or `token`: where the contract's own entry is custody or reserve, a user path must not credit, debit or authorize it.
7. Edges `i128::MAX`, `i128::MIN` (negated or `abs`) and sums of two near-max values: checked arithmetic or explicit bound (see arithmetic).
8. Empty `Vec`: must not divide by length, skip a required check, or return an unearned default.
9. `deadline`/`expiration_ledger`/`live_until`: compare to `env.ledger().sequence()` or `timestamp()` by matching unit (ledgers vs seconds); past must fail, far-future bounded by max TTL.
10. Slippage and limit arguments (`min_out`, `max_in`): the caller may pass `min_out = 0` or `max_in = i128::MAX`; the check must hold against the amount actually moved.
11. `u32` index or id: out-of-range or unknown id must fail rather than create a default entry.
## Theorem shapes
- Precondition per argument: `amount < 0 → ep env a = .fail _` (cf. `negative_amount_rejected`, `transfer_negative`, `mint_negative`).
- Zero no-op: `amount = 0 → ok → env'.store = env.store` (no library lemma yet).
- Alias split: `from = to → ok → balOf from env' = balOf from env` (cf. `transfer_self_preserves_balance`); separately `from ≠ to → …`.
- Token allowlist: `ok → token = stored_token env` (no library lemma yet); then other-token frame via `sacTransferOn_preserves_other_token`.
- Expiry: `deadline < ctx.time.sequence → fail` (cf. `transferRole_rejects_past_deadline`, `expired_allowance_zero_and_blocks_positive_spend`).
## Counterexample hypotheses
- `ids = [7, 7]`; `ids = []`; `token_in = token_out`.
- `token = attacker_contract` whose `balance` returns `i128::MAX`.
- `min_out = 0` on a manipulated pool; `max_in = i128::MAX`.
- `deadline = 0`; `deadline = u32::MAX`; a timestamp passed where a ledger sequence is compared.
## Output
- intent: observations name arguments; aliasable keys still get a relation (the sum over equal keys covers aliasing).
- discover/review: each argument value that succeeds wrongly is a scenario "argument condition -> consequence" (flagged where offered, else open issue).
- propose/review: a claim missing a needed argument precondition, or claiming one the code does not enforce, is "open".
