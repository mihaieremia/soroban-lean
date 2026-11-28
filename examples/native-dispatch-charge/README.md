# Native dispatch charge

```sh
python3 scripts/test_native_dispatch_charge.py \
  --host /path/to/rs-soroban-env \
  --output .soroban-lean/native-dispatch-charge \
  --charon /path/to/release/charon \
  --aeneas /path/to/release/aeneas \
  --aeneas-library /path/to/release/backends/lean
```

The checker verifies the pinned dispatch expression and the LLBC for `Host::charge_budget`, `Budget::charge`, and Wasmi's host-error trap constructor. It reads the cost type and iteration count from that extraction and uses the checked RefCell receipt to derive the returned trap and budget state. On contention it returns the context error with no charge receipt. For an available, normal budget with the expected input shape, the result and resource counters agree with the Lean meter, including on CPU or memory limit rejection.

The interpretation uses live host and budget referents, the audited normal-path RefCell state transition, and the host-error payload stored in Wasmi's trap box. The report includes the direct Aeneas diagnostic for the dynamic host-error type.
