# Link the production deadline calculation to a compiled Soroban guest

Run from the repository root with the [host extraction prerequisites](../host-extraction/README.md),
Stellar CLI 30.0.1, rustc 1.100.1, the Wasm target, wasm-tools and cached dependencies
for the two Cargo locks. Use a fresh directory.

```sh
python3 experiments/ledger-reference/link.py --out .srbl/ledger-link
```

The runner extracts the actual host 30.0.1 deadline functions with Charon and
Aeneas. In parallel it compiles [the Rust fixture](Fixture.rs) against SDK 30.0.0,
validates the pinned module, checks a changed instruction is rejected by Lean,
and executes the original guest on the enforcing host. Twelve finite observations
check the returned ScVal, unchanged read-only ledger entries and TTLs, and empty
events. The measured CPU and memory figures are observations only.

[Remaining.lean](Remaining.lean) interprets the compiled body of `remaining`.
The module header binds the two imports, types, export index, body length and
locals. The interpreter reduces instruction sequences for U32 packing and
unpacking directly. It assumes validation, successful instantiation and import
dispatch. The all-input arithmetic proof covers every pair of canonical U32
import values, including saturation.

[Link.lean](Link.lean) proves the guest returns the encoded maximum TTL minus
one, saturating at zero, for every matching ledger snapshot with a successful
extracted deadline and sufficient modeled budget for both imports. The first
call supplies the sequence, and the second uses the budget left by the first.
The final statement digest is checked after compiling fresh dependencies.

The theorem does not prove that the production VM implements this interpreter,
that the runtime takes the modeled charge trace, or that the Rust compiler
preserves arbitrary programs. The SDK call is related by its decoded semantics.
The extracted methods belong to the host dependency. Production state access,
VM dispatch and full import correspondence remain open.

## Compose ABI and charge proofs

```sh
python3 experiments/ledger-reference/integrated.py --out .srbl/ledger-integrated
```

This command also requires the cached dependencies for [ABI extraction](../abi-extraction/README.md)
and [budget extraction](../budget-extraction/README.md). It rebuilds all three proof
chains in parallel. [Integrated.lean](Integrated.lean) uses production-derived
`soroban-env-common` 30.0.1 packing and unpacking for the two input words and final
return, and composes successful ordinary CPU and memory debits for both imports.
It checks the resulting budget state after each import.

[Rates.lean](Rates.lean) reads coefficients from the two extracted cost arrays.
The runner hashes the production budget module and translates the 95 tracker
initialization arms by name. Lean checks the input shape and extracted XDR
discriminant of every category. For every finite list of cost events it proves
agreement on the result and both projected dimensions, including the first
failure. The cost schedule is unchanged by a successful or failed charge.

[FromTables.lean](FromTables.lean) derives both charge lists for the successful
guest from the original tables and two fuel amounts. [Outcome.lean](Outcome.lean)
separately proves the result and final budget of the deadline import for every
matching ledger snapshot, including exhaustion and deadline overflow. The
adapter specifies dispatch order and the conversion of a missing deadline to
a host error. The VM's choice of trace and consumed fuel, tracker access,
integrity checks and production dispatch remain open.

Run these controls after the integrated command. They recompile a baseline
and require Lean to reject a changed fuel input shape and a swapped cost index.

```sh
python3 experiments/ledger-reference/controls.py --evidence .srbl/ledger-integrated --out .srbl/ledger-controls
```
