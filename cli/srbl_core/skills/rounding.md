---
name: rounding
version: 1
description: Packet divides, scales or converts between assets, shares, debt, fees or rates; every rounding must favour the contract, never the caller.
stages: [intent, discover, review, propose]
classes: [rounding]
triggers: [shares, "/", div_, mul_div, checked_div, wad, "_ray", "1e27", bps, redeem, withdraw, borrow, repay, ceil, floor, round, exchange_rate, "10_000"]
links: [aeneas-bridge/SorobanLeanAeneas/Rounding.lean, aeneas-bridge/SorobanLeanAeneas/RoundingSigned.lean, SorobanLean/OpenZeppelin/Math.lean]
---
## Checks
1. First write a direction table per quotient: what the caller receives rounds down; what the caller owes or burns rounds up.
2. Vault: deposit → shares minted floor; mint(shares) → assets charged ceil; redeem(shares) → assets paid floor; withdraw(assets) → shares burned ceil.
3. Debt: borrow → debt recorded ceil; repay → debt credited floor; interest to debt ceil, to suppliers floor; fee charged ceil; collateral seized floor.
4. Name each divisor's scale (BPS `10_000`, WAD `10^18`, RAY `10^27`, `10^decimals`); counting scale factors and mul-before-div: see arithmetic.
5. Rust `/` on `i128` truncates toward zero: equals floor when the exact quotient is ≥ 0, rounds toward zero (up) when operands differ in sign. Demand the sign proof.
6. Half-up `(x * y + d / 2) / d` pays the caller up to half a unit: reject it where 2 or 3 apply.
7. One helper used for both directions is wrong for one of them; chained floors compound.
8. Zero charged for nonzero received must fail (zero shares burned, zero assets charged, zero debt, zero fee); zero received for nonzero paid is caller dust: open, not a scenario. A deposit minting 0 shares is a finding.
9. Round trips never profit: deposit then redeem, borrow then repay, swap and back return ≤ input.
10. Splitting never profits: N calls of `x` never beat one call of `N * x`; test the smallest `x` that rounds to 0.
## Theorem shapes
- Caller receives: `IsFloorSigned (assets * totalShares) totalAssets shares` (`floorDivSigned_isFloorSigned`, `ediv_isFloor`, `divFloor_isFloor`).
- Caller owes: `IsCeilSigned n d q` (`ceilDivSigned_isCeilSigned`, `ceilDiv_isCeil`, `divCeil_isCeil`).
- Truncating code: `truncFloor_isFloorSigned`, `truncCeil_isCeilSigned`; for `0 < d` `tdiv_floor_adjust_eq_ediv`, `tdiv_ceil_adjust_eq_ceilDiv`.
- Mul-div: `I128FixedPoint.mul_div_floor_spec`, `mul_div_ceil_spec`; gap ≤ 1: `IsFloorSigned.le_isCeilSigned`, `IsCeilSigned.sub_floor_le_one`.
- Round trip: `deposit_redeem_roundtrip_le`, `floor_then_floor_le`, `mulDivFloor_roundtrip_le`.
- Half-up: `IsHalfUp n d q` (`halfUp_isHalfUp`, `isHalfUp_iff_isFloor`), not `IsFloor n d q`.
- `0 < assets → 0 < shares` on success; `f x + f y ≤ f (x + y)`; `net + fee = amount` (no library lemma yet).
## Counterexample hypotheses
- Vault totalAssets=1000, totalShares=100: floor in `withdraw(assets=9)` burns `9*100/1000 = 0` shares and pays 9. Repeat.
- Same Vault: `deposit(assets=9)` mints 0 shares and still takes 9.
- Pool index 1.000000001 RAY: floor in `borrow(1)` records debt 0. Ceil in `repay(1)` clears a debt share worth more than 1 paid; repeat.
- Fee `amount * bps / 10_000` with amount=99, bps=100 is 0; 100 such calls avoid the fee on 9900.
- `-7 / 2` is `-3` in Rust, floor is `-4`; `totalShares = 0`; `totalAssets = 0`.
## Output
- discover: wrong direction → hypothesis form with scenarios giving literal state and amounts (no predicate in the same answer).
- review: wrong direction → scenario (flagged where offered, else open issue); unknown sign/scale or unproven → open.
- intent: converted quantities (shares, debt) are not the nominal argument; never emit them as a `storage_reconciliation` amount.
- propose: keep the requirement's direction; never swap floor and ceil or add `0 ≤ n` so a truncating body passes.
