# Final fuel settlement for x/2

Use completed evidence directories from `test_native_dispatch_x2.py` and `test_native_wasmi_export.py`.

```sh
python3 scripts/test_native_x2_final_settlement.py \
  --dispatch-evidence .soroban-lean/native-dispatch-x2 \
  --export-evidence .soroban-lean/native-wasmi-export \
  --output .soroban-lean/native-x2-final-settlement
```

The composition passes the post-dispatch caller and budget cell to the checked native `return_fuel_to_host` relation. After admission, those are the exact caller and cell from the dispatcher refill. Successful settlement resets Wasmi's consumed and total counters and preserves the store identity, data, and caller instance. The host charges only consumed fuel, so unused fuel is cleared without a host charge.

A failed final settlement takes precedence over the pending return or trap. A rejected charge retains the store and the budget cell produced by that charge attempt. If settlement succeeds, the extracted Soroban return path preserves the canonical ledger-version word or the original ledger host-error word.

The direct composition assumes no further fuel debit or budget update between dispatcher exit and final settlement. The generic `finish` function accepts a terminal store after any separately verified continuation. Store acquisition, trap downcasting and diagnostics, and relative object conversion remain interfaces.
