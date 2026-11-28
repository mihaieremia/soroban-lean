# Single-i64 Wasmi export return

```sh
python3 scripts/test_native_wasmi_export.py \
  --host "$SOROBAN_HOST_CHECKOUT" \
  --engine "$SOROBAN_WASMI_CRATE" \
  --crate "$WASMI_CORE_CRATE" \
  --charon "$AENEAS_TOOLS/charon" \
  --aeneas "$AENEAS_TOOLS/aeneas" \
  --aeneas-library "$AENEAS_LEAN" \
  --output .soroban-lean/native-wasmi-export
```

The source audit follows the Wasmi root return, value-stack drain, and dynamic result write into the Soroban VM. The root model assumes zero values to drop, one live result, a synchronized cursor, and no suspended caller. Lean relates that observation to both explicit and implicit return from the corresponding Wasm frame.

Charon and Aeneas translate the native untyped-value conversion, Soroban return-word marshal, and built-in trap-to-error conversions. Lean checks that the dynamic writer preserves all 64 bits. The projected Soroban return first checks the outcome of final fuel settlement. A settlement failure wins over a pending result or trap. After successful settlement, the projection validates the return word, preserves a Soroban host-error word, and converts every built-in Wasmi trap code to its corresponding Soroban error word.

The native probe invokes six minimal modules through the pinned Soroban VM. It checks explicit and implicit high-bit returns, a structurally invalid return, a Wasm trap, a Soroban host trap, and an incompatible result count. A direct Wasmi call also verifies dynamic output preparation and that the trap does not write a result. The generated report records the exact input artifact hashes and the checked theorem names.

The extracted control takes the final settlement and trap classification as inputs. The proof observes error words and uses the value-integrity predicate checked by the separate native value-ABI suite. Store borrow state, diagnostic payloads, dynamic trap downcasting, and relative-object lookup remain interfaces.
