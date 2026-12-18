---
name: rounding
version: 1
description: Packet divides, scales or converts between assets, shares, debt, fees or rates; every rounding must favour the contract, never the caller.
stages: [intent, discover, review, propose]
classes: [rounding]
triggers: [shares, "/", div_, mul_div, scaled_mul_div, checked_div, wad, "_ray", "1e27", bps, redeem, withdraw, borrow, repay, ceil, floor, round, exchange_rate, "10_000"]
links: [aeneas-bridge/SorobanLeanAeneas/FixedPointMathSpecs.lean, aeneas-bridge/SorobanLeanAeneas/Rounding.lean, aeneas-bridge/SorobanLeanAeneas/RoundingSigned.lean, SorobanLean/OpenZeppelin/Math.lean]
---
## Checks
1. Write a direction table per quotient: caller receives -> floor; caller owes or burns -> ceil. Cover all scalar types: `i64`, `u64`, `i128`, `u128`, `I256`, `U256`, `FixedPoint`, `SorobanFixedPoint`, `mul_div_*`, `scaled_mul_div_*`, inline `/`.
2. Vault: deposit → shares minted floor; mint(shares) → assets charged ceil; redeem(shares) → assets paid floor; withdraw(assets) → shares burned ceil.
3. Debt: borrow → debt ceil; repay → debt credited floor; interest to debt ceil, to suppliers floor; fee ceil; collateral seized floor.
4. Name each divisor's scale (BPS `10_000`, WAD `10^18`, RAY `10^27`, `10^decimals`); check mul-before-div and overflow.
5. Rust `/` on signed ints (`i64`, `i128`) truncates toward zero, equal to floor only when `0 ≤ n` and `0 < d`; inline `(a*b)/d` requires positivity/floor checks.
6. Half-up `(x * y + d / 2) / d` pays the caller up to half a unit: reject where floor or ceil is required.
7. Shared helper used for opposite-direction flows fails one of them; chained floors compound.
8. Zero charged for nonzero received (0 shares burned, 0 debt, 0 fee) is a critical finding; deposit minting 0 shares is a finding.
9. Verify over extracted `Funs.lean` + `FixedPointMathSpecs.lean`, and confirm wrong-direction witnesses natively via `witness_replay.replay_snippet`.
## Theorem shapes
- Signed/unsigned floor & ceil across `FixedPointMathSpecs`: `{i,u}64_fixed_{mul,div}_{floor,ceil}_is{Floor,Ceil}Signed`, `{i,u}128_{fixed,soroban_fixed,mul_div,scaled_mul_div}_{floor,ceil}_is{Floor,Ceil}Signed`, `{i,u}256_{mul_div,soroban_fixed}_{floor,ceil}_is{Floor,Ceil}Signed`.
- Refutation (`actual ≠ required`): `isCeilSigned_not_isFloorSigned_of_not_dvd`, `isFloorSigned_not_isCeilSigned_of_not_dvd`.
- Round trip: `deposit_redeem_roundtrip_le`, `floor_then_floor_le`, `mulDivFloor_roundtrip_le`.
- Half-up: `IsHalfUp n d q`, not `IsFloor n d q`.
## Counterexample hypotheses
- Vault totalAssets=3, totalShares=2: `redeem(1)` with ceil pays 2 > floor 1; `withdraw(assets=9)` with floor burns 0 shares.
- Deposit(assets=9) mints 0 shares and keeps 9; fee `amount * bps / 10_000` rounds to 0 on small amounts.
- `-7 / 2` is `-3` in Rust vs floor `-4`; `totalShares = 0` or `totalAssets = 0`.
## Output
- discover: wrong direction → hypothesis form with scenarios giving concrete state and amounts.
- review: wrong direction → scenario (`refuted` in `llbc_accounting`, confirmed via native replay); unproven sign/scale → open.
- propose: bind to extracted `FixedPointMathSpecs` theorem matching exact type (`i64`/`u64`/`i128`/`u128`/`i256`/`u256`).
