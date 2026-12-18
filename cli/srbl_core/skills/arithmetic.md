---
name: arithmetic
version: 1
description: Packet does integer arithmetic on amounts, rates, decimals or timestamps; find the inputs where it overflows, traps, wraps or scales wrongly.
stages: [discover, review, propose]
classes: [arithmetic]
triggers: [i64, u64, u128, i256, u256, checked_, wrapping_, saturating_, " as ", pow, decimals, "*", "/", wad, bps, scale, overflow]
links: [aeneas-bridge/SorobanLeanAeneas/FixedPointMathSpecs.lean, aeneas-bridge/SorobanLeanAeneas/Int256Specs.lean, aeneas-bridge/SorobanLeanAeneas/Rounding.lean, SorobanLean/OpenZeppelin/Math.lean, SorobanLean/Host/StellarAsset.lean]
---
## Checks
1. Bound every quantity across `i32`/`u32`/`i64`/`u64`/`i128`/`u128`/`I256`/`U256`: amounts `0 ≤ x ≤ MAX`, bps ≤ `10_000`. Missing caller bound is an `arg_validation` finding.
2. For each `+ - *`, `checked_*`, `pow`, find in-bound inputs whose result overflows or returns `None`.
3. `wrapping_*`/`saturating_*` storing a corrupted number or locking funds → scenario. Never guess overflow-checks build settings without Cargo.toml.
4. `checked_*` returning `None` must fail; `unwrap_or(0)`, MAX or skipped branch is silent loss.
5. Each lossy cast (`i128 as u64`, `u128 as i128`, `i64 as u32`, etc.) must use `try_into`/`try_from` or an explicit range guard before `first_effect_pc`.
6. Every divisor/denominator/scale in `i64`/`u64`/`i128`/`u128`/`I256`/`U256` must be proved nonzero (`> 0` / `!= 0`) across reachable states.
7. Multiply before divide (`a * b / d`), widening to `I256`/`U256` or `mul_div` when intermediate `a * b` can overflow `i64`/`u64`/`i128`/`u128`.
8. Decimals: `10^(d_out - d_in)` checks both exponent signs and factor cancellation.
9. BPS, WAD, RAY: product divided by scale once; quotient multiplied by scale once.
10. Tiny denominator (`1` share / `1` liquidity) amplifies ratio error; bound ratio and check `a - b` underflow (`u64`/`u128`/`U256`) and `MIN / -1`.
## Theorem shapes
- In range: `InRange (a * b) → mul a b ⦃ r => r = a * b ⦄` (`SdkI256.mul_spec`, `add_spec`, `sub_spec`, `pow_spec`, `checked_mul_spec`).
- Out of range fails: `SdkI256.mul_overflow`, `add_overflow`, `div_by_zero`, `i64_mul_div_floor_div_zero`, `u64_mul_div_floor_overflow`, `u128_mul_div_floor_mul_overflow`, `u256_mul_div_floor_div_zero`.
- Narrowing: `to_i128_spec` under `-2^127 ≤ v ∧ v < 2^127`, `FitsI128`, `i128_mul_fitsI256`.
- FixedPoint specs across `i64`/`u64`/`i128`/`u128`/`i256`/`u256` via `FixedPointMathSpecs.lean`.
## Counterexample hypotheses
- `a = b = 10^20` in `i128`; `amount as u64` with `amount = 2^64 + 5`; `x as i128` with `x: u128 = 2^127`.
- Token decimals 7 vs 18; `divisor = 0` (`total_shares = 0`); negative sign mismatch in `i64`/`i128` cast.
## Output
- discover: wrong stored number, lossy cast, or scale error → hypothesis form with scenarios.
- review: omitted intermediate bound, divisor nonzero check, or cast range → open (`unchecked_lossy_cast_or_overflow` / `zero_divisor_or_denominator`).
- propose: discharge bounds from extracted hypotheses without weakening or adding unchecked `InRange` premises.
