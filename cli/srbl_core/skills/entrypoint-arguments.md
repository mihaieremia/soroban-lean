---
name: entrypoint-arguments
version: 1
description: Public endpoint taking amounts, Addresses, token contracts, Vecs, limits or ledger deadlines from the caller; loads on most value-moving endpoints
stages: [intent, discover, review, propose]
classes: [argument-validation, argument-aliasing, untrusted-token]
triggers: [amount, "vec<", deadline, expiration, "token:", "asset:", min_out, max_in, "address", "bytesn<", bps, ratio]
links: [SorobanLean/OpenZeppelin/FungibleToken.lean, SorobanLean/Host/StellarAsset.lean, aeneas-bridge/SorobanLeanAeneas/CrossContract.lean, cli/srbl_core/arg_validation.py]
---
## Checks
1. Audit every ABI parameter (`i/u{32,64,128}`, `I256`/`U256`, `Address`, `Vec`, `Map`, `Bytes`, `BytesN`, `Option`, structs/enums) before `first_effect_pc`: classify `pre_auth`, `post_auth_pre_effect`, `post_effect_late`, or `missing`.
2. Signed `i32`/`i64`/`i128`/`I256` amount/fee/rate: negative or zero must fail before storage write or transfer.
3. Any parameter used as divisor/denominator/weight/scale must reject zero (`!= 0` / `> 0`) before math or division.
4. Fee/bps/slippage/window parameters (`bps`, `fee_bps`, `max_in`, `min_out`, deadlines) must have explicit upper/lower bounds before effect.
5. Aliased addresses (`from == to`, `token_in == token_out`, `user == env.current_contract_address()`) must fail or match the alias invariant.
6. Caller-chosen contract `Address` used in `token::Client` or `invoke_contract` must equal a stored/allowlisted address.
7. Narrowing casts (`as u64`, `as i128`, `as u32`) require checked conversions or explicit range checks before first effect.
8. Empty or unbounded `Vec`/`Map`/`Bytes`/`String` must be checked with `!is_empty()` / max length before indexing or dividing by `len()`.
9. Enum variants, `Option` values, and `#[contracttype]` struct invariants must be validated before writing storage or dispatching calls.
10. Late checks (`check_pc > first_effect_pc`, after external call or storage write) are defective (`late_validation_after_effect`).
## Theorem shapes
- Precondition per argument (`Funs.lean`): `bad_arg p → ep env a = .fail _` (`proved_guarded` when verified pre-effect).
- Execution-order separation: check runs before `first_effect_pc` (`pre_auth` or `post_auth_pre_effect`), never `post_effect_late`.
- Alias split: `from = to → ok → balOf from env' = balOf from env`; token allowlist before `sacTransferOn`.
- Refutation: concrete invalid witness accepted by `ep` in Lean + confirmed natively via `witness_replay.replay_call` (`refuted_confirmed`).
## Counterexample hypotheses
- Signed `amount = -1` or `0`; divisor `total_shares = 0`; `fee_bps = 100_001`; `ids = []` or `[7, 7]`.
- `token_in = token_out`; `user = env.current_contract_address()`; `amount as u64` with `amount > u64::MAX`.
- Validation check executed after external call or `storage().set()`.
## Output
- intent: observations name arguments; aliasable keys still get a relation covering equal keys.
- discover/review: each invalid or late-checked input is a scenario `"param condition -> effect reached"` (`arg_validation` finding).
- propose/review: missing precondition or unverified check stays `"open_unverified"` until proved over `Funs.lean`.
