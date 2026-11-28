# Native Soroban U256 arithmetic

```sh
python3 scripts/test_native_u256.py \
  --host /path/to/rs-soroban-env \
  --ethnum-crate /path/to/cargo/cache/ethnum-1.5.3.crate \
  --output .soroban-lean/native-u256 \
  --charon /path/to/release/charon \
  --aeneas /path/to/release/aeneas \
  --aeneas-library /path/to/release/backends/lean
```

The checker uses the pinned Soroban host's Cargo build graph to locate its resolved `ethnum` source and compares that source with the locked registry archive. The extraction uses the little-endian native kernels with no optional `ethnum` features. It translates the checked and overflowing arithmetic paths, including the 64-bit limb multiplication and the overflow checks above it.

The Lean proofs cover every pair of native `U256` operands. Addition and multiplication return the exact value below `2^256`. Subtraction returns the exact difference when the right operand is at most the left operand. The kernel returns `None` in each out-of-range case. The checker also verifies the pinned host macro invocations for the three trapping imports and the three nullable imports. The shared macro routes the kernel's `None` to `Object/ArithDomain` or guest `Void`, respectively.

The proof models the Rust `MaybeUninit` operations on a local slot and the two borrowed primitive bit operations. Operand decoding, host object access, metering, result encoding, and Wasmi dispatch are outside the arithmetic proof.
