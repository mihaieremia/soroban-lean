# Native U256 addition in the Soroban host

```sh
python3 scripts/test_native_u256_host.py \
  --host /path/to/rs-soroban-env \
  --ethnum-crate /path/to/cargo/cache/ethnum-1.5.3.crate \
  --output .soroban-lean/native-u256-host \
  --charon /path/to/release/charon \
  --aeneas /path/to/release/aeneas \
  --aeneas-library /path/to/release/backends/lean
```

The checker audits the unchanged pinned `VmCallerEnv` methods for `i/n` and `i/H`, their common conversions, object access, and the forwarding and metering calls they use. The Lean interpretation composes those paths with the extracted `ethnum` addition theorem, the native budget RefCell receipts, and the existing integer and object table models.

The arithmetic charge precedes the left and right operands. A small operand contributes no visits. Each object operand retrieves four pieces in order, with one `VisitObject` for the common integrity check and a second `VisitObject` for each native getter. A large result charges `MemAlloc` for 64 bytes, appends the `HostObject`, then checks integrity with `VisitObject`. Budget errors retain the prior writes, including the appended result when its final integrity charge fails. Arithmetic overflow yields `Object/ArithDomain` for `i/n` and `Void` for `i/H`.

The proof uses the reviewed LLBC interpretation for host control and the directly checked Lean translation for the arithmetic kernel. Its object-table boundary assumes canonical U256 values with absolute handles, valid table indices below `2^31`, available object borrows during the covered accesses, and the projected vector append. It assumes disabled tracing and diagnostics and preserves host error type and code through the error conversion interface. The outer Wasmi dispatcher and native object borrow and allocator internals remain separate proof obligations.
