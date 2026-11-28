# Source-pinned ledger-version import

The Protocol 30 environment macro defines `x/2` as `get_ledger_version` with no Wasm arguments, a single `i64` wire result, and no import-specific protocol bounds. Its `U32Val` result travels inside that `i64`. The native host registers `dispatch::get_ledger_version` under that symbol. Wasmi looks up both names and compares the complete function type.

```sh
python3 scripts/test_native_linker_x2.py \
  --host "$SOROBAN_HOST_CHECKOUT" \
  --engine "$PINNED_WASMI_CRATE" \
  --charon "$AENEAS_TOOLS/charon" \
  --aeneas "$AENEAS_TOOLS/aeneas" \
  --aeneas-library "$AENEAS_LEAN" \
  --output .soroban-lean/native-linker-x2
```

The checker archives the pinned host revision and checks the source and Wasmi archive hashes. It specializes the host's environment macro to the selected row and uses Wasmi's native scalar type and result arity to build the Rust linker projection. Charon and Aeneas translate that projection. Lean checks the decision for arbitrary projected inputs and proves it agrees with the `GuestContext` import check for every in-bounds Wasm signature.

The runtime probe also constructs the original minimal and maximal linkers. It verifies acceptance of the checked signature, rejection of wrong arity or result type, and rejection of an unknown module or field. Its parsed Soroban VM runs the exact bytes compiled from [version.wat](./version.wat) and observes the canonical `U32Val` for protocol 30.

The projection models one-byte symbols and tests the function signature after the import is decoded. It uses a UTF-8 byte-slice model for Rust's `str::as_bytes`. The Wasmi interner, linker map mutation, allocation, and arbitrary native module instantiation remain separate correspondence obligations. See the generated `native-linker-x2.json` for the checked theorem names, source and artifact hashes, and native observations.
