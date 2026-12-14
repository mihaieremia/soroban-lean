---
name: arithmetic
version: 1
description: Packet does integer arithmetic on amounts, rates, decimals or timestamps; find the inputs where it overflows, traps, wraps or scales wrongly.
stages: [discover, review, propose]
classes: [arithmetic]
triggers: [u128, i256, u256, checked_, wrapping_, saturating_, " as ", pow, decimals, "*", "/", wad, bps, scale, overflow]
links: [aeneas-bridge/SorobanLeanAeneas/Int256Specs.lean, aeneas-bridge/SorobanLeanAeneas/Rounding.lean, SorobanLean/OpenZeppelin/Math.lean, SorobanLean/Host/StellarAsset.lean]
---
## Checks
1. First bound every quantity from type and role: amounts `0 ≤ x ≤ i128::MAX`, bps ≤ `10_000`. An unstated bound on a caller argument is a missing check; stored values inherit bounds from their writes.
2. For each `+ - *` and `pow`, find in-bound inputs whose true result leaves the type. Plain ops with overflow checks panic and roll back: an overflow panic that only rejects the call → open issue.
3. `wrapping_*`/`saturating_*` storing a wrong number, or funds permanently locked from reachable state → scenario. The build profile is not in the packet: never claim a wrap from it.
4. `checked_*` returning `None` must fail the call; `unwrap_or(0)`, MAX or a skipped branch is a silent loss.
5. Each `as` cast claims fit: negative `i128 as u128`, `u128 as i128` above `2^127 - 1`, `as u64`/`as u32` truncation. Require `try_from` or a bound.
6. Each divisor is nonzero in every reachable state (empty Pool, zero supply, zero price); a trap there can lock funds.
7. Multiply before divide (`a / b * c` loses up to `c` units), then show `a * b` fits below `2^127 ≈ 1.7 * 10^38`; else require a widening mul-div (i256).
8. Decimals: conversion uses `10^(d_out - d_in)`; check both signs of the exponent, `10.pow` overflow, and that scales cancel exactly once.
9. BPS, WAD, RAY: a product of two scaled values is divided by the scale once; a quotient multiplied once. Count the factors.
10. A tiny denominator (1 share, 1 unit of liquidity) makes `x * total / denom` explode; bound the ratio.
11. `a - b` with `b > a` traps (unsigned) or goes negative; `MIN / -1`, `-MIN`, `abs()` of MIN overflow.
## Theorem shapes
- In range: `InRange (a * b) → mul a b ⦃ r => r = a * b ⦄` (`SdkI256.mul_spec`, `add_spec`, `sub_spec`, `pow_spec`, `checked_mul_spec`).
- Out of range fails: `SdkI256.mul_overflow`, `add_overflow`, `sub_overflow`, `div_by_zero`, `div_min_neg_one`, `SdkU256.sub_underflow`.
- Narrowing: `to_i128_spec` under `-2^127 ≤ v ∧ v < 2^127`, else `to_i128_none`; `FitsI128`, `i128_mul_fitsI256`.
- Widened mul-div succeeds iff the quotient fits: `mul_div_floor_phantom_overflow_total`, `checkedMulDivI128_eq_some_iff`.
- `as` under a bound; scaling by `10^(d_out - d_in)` (no library lemma yet).
## Counterexample hypotheses
- `a = b = 10^20`: `a * b = 10^40 > 2^127`; plain `*` panics though `a * b / 10^27` fits.
- `amount as u64` with `amount = 2^64 + 5` stores 5; `x as i128` with `x: u128 = 2^127` is negative.
- Token of 7 decimals against one of 18: factor `10^11` applied twice or inverted; `d_in > d_out` with unsigned exponent.
- Divisor `total_shares = 0` or `price = 0`; `now == last_update`; an index after 10^6 accruals.
## Output
- discover: a wrong stored number, locked funds or scale error → hypothesis form with scenarios; pure arithmetic with no defect → predicate with domain "representable" and every intermediate bound.
- review: claim omitting an intermediate bound, divisor condition or cast range → open; wrong stored number or reversed sign → scenario (flagged where offered, else open issue).
- propose: discharge bounds from hypotheses; never add `InRange` or `d ≠ 0` assumptions the statement lacks.
