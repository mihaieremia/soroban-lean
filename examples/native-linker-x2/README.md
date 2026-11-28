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

## Check the linked fixture against the dispatcher

```sh
python3 scripts/test_native_dispatch_x2.py \
  --host "$SOROBAN_HOST_CHECKOUT" \
  --crate "$PINNED_WASMI_CRATE" \
  --wasmi-core "$PINNED_WASMI_CORE_CRATE" \
  --xdr "$PINNED_STELLAR_XDR_CRATE" \
  --charon "$AENEAS_TOOLS/charon" \
  --aeneas "$AENEAS_TOOLS/aeneas" \
  --aeneas-library "$AENEAS_LEAN" \
  --check-fixture \
  --output .soroban-lean/native-dispatch-x2
```

The checker passes the bytes used by the native linker probe to Lean and reads the compiled instructions under Soroban's pinned fuel configuration. Lean checks the observed 69-unit block charge and the fixture's decoded `run` export. From the start of that block, the proof compares the return or trap, budget, and Wasmi fuel against the extracted counter and dispatcher. The proof uses a projection of the shared Rust caller state. Its observations precede final invocation settlement. The report records the exact Wasm hash, compiled instructions, and proof boundaries.

## Compose the fixture through final Host settlement

Use the evidence directories from the compiled-prefix, Wasmi address, Host alias, and export audits. The optional native runtime report must use the same Wasm bytes and compiled-prefix report.

```sh
python3 scripts/test_native_x2_invocation.py \
  --prefix "$X2_PREFIX_EVIDENCE" \
  --address "$X2_ADDRESS_EVIDENCE" \
  --rc "$DISPATCH_RC_EVIDENCE" \
  --export "$WASMI_EXPORT_EVIDENCE" \
  --preflight "$X2_PREFLIGHT_EVIDENCE" \
  --store-borrow "$VM_STORE_BORROW_EVIDENCE" \
  --dynamic-admission "$WASMI_DYNAMIC_ADMISSION_EVIDENCE" \
  --runtime "$X2_VM_EVIDENCE" \
  --output .soroban-lean/native-x2-invocation
```

The artifact theorem checks the encoded result, complete meter, and fuel counters from raw VM entry through final settlement. It covers the three argument-vector charges for the empty argument list, the subsequent `InvokeVmFunction` charge, and refill from the post-charge budget. The preflight evidence checks selection of the nullary `run` export under the native symbol and shared store-borrow projections. The Store evidence verifies that the mutable guards for refill, Wasmi execution, and settlement release before the next operation. Adding dynamic admission evidence also checks that the decoded export prepares one i64 result slot. The proof uses the admitted Wasmi root frame and the checked arena and shared Host projections. Raw pointer validity, native unwind, and outer Stellar transaction admission and commit remain separate proof obligations.
