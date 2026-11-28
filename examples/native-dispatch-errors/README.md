# Native x/2 result and error paths

```sh
python3 scripts/test_native_dispatch_errors.py \
  --host /path/to/rs-soroban-env \
  --output .soroban-lean/native-dispatch-errors \
  --charon /path/to/release/charon \
  --aeneas /path/to/release/aeneas \
  --aeneas-library /path/to/release/backends/lean
```

Aeneas translates the x/2 augmentation wrapper, `Host::augment_err_result`, and the production implementation of `maybe_get_debug_info`. Lean proves that the wrapper returns the original `U32Val` or `HostError`.

The escalation proof interprets the checked LLBC for `Host::error`, its diagnostic guard, and Wasmi's host-error trap boxing. It preserves the packed Error when the diagnostic level is disabled or the diagnostic borrow fails. Composing both steps returns the original type and code for a valid packed error. The interpretation assumes a live host referent, the observed diagnostic borrow outcome, normal Rust return and drop, and that the Wasmi trait object carries the boxed host error. The report records the direct Aeneas diagnostic for the trait object. Its scope is the result payload before the later fuel refill.
