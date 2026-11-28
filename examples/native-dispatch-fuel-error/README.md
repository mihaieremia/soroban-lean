# Wasmi fuel errors in the Soroban dispatcher

The checker audits the pinned Rust conversions used when settlement or refill returns a Wasmi store error. It checks the original Store match, Soroban's tagged error word, and Wasmi's host-error trap constructor.

| Wasmi Store error | Soroban host trap | Raw error word |
|---|---|---|
| FuelMeteringDisabled | WasmVm/InvalidAction | `0x0000000600000103` |
| OutOfFuel | Budget/ExceededLimit | `0x0000000500000703` |

Run the checker with the host checkout and the three crate archives listed in its lockfile.

```sh
python3 scripts/test_native_dispatch_fuel_error.py \
  --host /path/to/rs-soroban-env \
  --engine /path/to/soroban-wasmi-0.31.1-soroban.29.0.0.crate \
  --crate /path/to/wasmi_core-0.13.0.crate \
  --xdr /path/to/stellar-xdr-30.0.0.crate \
  --charon /path/to/release/charon \
  --aeneas /path/to/release/aeneas \
  --aeneas-library /path/to/release/backends/lean \
  --output .soroban-lean/native-dispatch-fuel-error
```

Aeneas cannot translate the dynamic host-error trait in Wasmi's trap. Lean checks the payload in a normal-path interpretation of the reviewed, hash-checked Charon LLBC. The interpretation assumes successful Rust allocation and observes the projected host error after boxing. A separate Rust probe produces each error with the corresponding Wasmi Store operation and downcasts the resulting trap to check the original payload.
