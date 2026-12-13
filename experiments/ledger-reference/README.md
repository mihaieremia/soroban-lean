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

## Whole guest outcomes

[GuestOutcome.lean](GuestOutcome.lean) sequences the two calls and compares
the compiled result to SDK `max_ttl` for every matching ledger snapshot,
starting budget and supplied pair of fuel counts. It proves that an import
failure retains the first failing state, that an unsupported result is
unreachable, and that the pricing tables are unchanged.

[Settlement.lean](Settlement.lean) models the final fuel return in
`vm.rs` after the guest call. This charge also runs on an import error and
can replace that error if settlement fails. A separate theorem relates the
refill formula to extracted CPU availability and cost lookup. The runner
checks hashes for VM dispatch, fuel management and the outer invocation.
These hashes identify the reference code. The ordering is modeled by hand.
Fuel observations are parameters, including the final amount to settle.
VM execution, trap creation, matching these amounts to actual Wasmi counters,
successful borrowing and fuel reset remain assumptions. The result concerns
the invocation after setup and before any further host processing.

Run the controls against a completed integrated run. They rebuild both
baseline modules, then check rejection of a stale second budget, a replaced
sequence word and an incorrect final fuel count.

```sh
python3 experiments/ledger-reference/guest_controls.py --evidence .srbl/ledger-integrated --out .srbl/guest-controls
```

## Derive fuel and check VM boundaries

The same integrated command now checks [FuelCounter.lean](FuelCounter.lean)
and [Prepaid.lean](Prepaid.lean). The latter computes the debit from the
compiled body. In the pinned straight-line fragment, the entry block prepays
both imports and all intervening arithmetic. Its debit is 157. A fresh
counter with fewer units traps before the first import and charges zero
consumed fuel. Otherwise the three fuel returns are 157, 0 and 0. The
`metered_agrees` theorem takes no fuel observations as inputs. It assumes
the modeled single-block translation, ordinary dispatch and reset semantics.
The [independent decoder](fuel_cost.py) checks source hashes and calibration.

Run these against the fresh integrated directory.

```sh
python3 experiments/ledger-reference/observe.py --evidence .srbl/ledger-integrated --out .srbl/ledger-metered
python3 experiments/ledger-reference/exhaustion.py --evidence .srbl/ledger-integrated --out .srbl/ledger-exhaustion
python3 experiments/ledger-reference/fuel_controls.py --evidence .srbl/ledger-integrated --observations .srbl/ledger-metered --out .srbl/ledger-fuel-controls
```

The observer adds logging at supply and return in a disposable host copy.
It compares the same fixture on the unmodified host, including the returned
XDR and final CPU and memory. Lean replays each distinct trace from the
first observed budget, checking fuel, CPU, net and peak memory and both
remaining balances. Controls move a debit without changing its total and
alter an intermediate net memory value.

The separate exhaustion harness uses public budget debits to leave 156,
157, 230, 231, 304 or 305 fuel units at guest entry. Both hosts report
Budget/ExceededLimit in all six trials. At 305 the guest fits and leaves
two CPU units, then subsequent host processing exhausts the budget.
The Lean replay stops at guest settlement. For that trial the successful
guest value is a model prediction, with only the final guest budget observed.
The outer error is independently asserted in Rust. Production VM equivalence,
general control flow, setup and postprocessing costs remain open.

## Replay the outer host call

Run the following after a fresh integrated build that includes
[Actions.lean](Actions.lean) and [Outer.lean](Outer.lean).

```sh
python3 experiments/ledger-reference/outer.py --evidence .srbl/ledger-integrated --out .srbl/ledger-outer
```

The general action theorem composes ordinary debits and saturating memory
refunds from extracted host code. Both peaks are monotone. The outer
theorem composes installation, invocation setup, guest settlement, memory
release and answer-dependent postprocessing. It includes a release on
setup failure after installation. It assumes the caller supplies the
correct order, costs and lifetime of these actions.

For the pinned fixture, the observer records a successful ordinary trace
and requires its digest to match. The replay uses the same fixed trace for
all CPU budgets, with 128 installation charges, four invocation setup
charges, the prepaid guest, a 1,048,592-byte release, and 34 postprocessing
charges on success. A separate unmodified host build checks each observation.
Both runners request sequence 100 and maximum TTL 10,000. Public debits
before invocation set the available CPU without changing the memory budget.

The sweep exercises each setup and postprocessing failure position and both
guest dispatches. Additional trials check exact CPU boundaries. The generated
Lean theorems check the projected result, CPU, net memory and peak memory.
The successful word is checked against the returned ScVal XDR. The runner
also requires rejection of a changed refund amount and a missing serialization
charge. This is finite trace evidence for this build. Automatic derivation
of all outer actions from Rust and full VM correspondence remain open.

## Exact CPU cutoff under the fixed trace

The integrated run also builds [Phase.lean](Phase.lean),
[GuestBound.lean](GuestBound.lean) and [Cutoff.lean](Cutoff.lean). The outer
runner checks the concrete lists against their required totals and generates
three separate statements from [Bound.lean.in](Bound.lean.in). The last one,
`Witness.concrete`, instantiates the extracted ledger and both 95-entry
dimensions. It checks every cost index and the projected schedule before
applying the theorem. Changing a serialization charge must break the
proof of the postprocessing totals.

For every UInt64 initial CPU count with that same peak, an empty memory
budget counter, default limits and rates, sequence 100, TTL 10,000 and the
pinned trace, the modeled invocation succeeds exactly when the starting
count is at most 99,173,345. Its 826,655 CPU units comprise 806,766 for
installation, 2,466 for setup, 1,218 for the guest and 16,205 after the
guest. Success returns 9,999 with 232,697 net and 1,278,723 peak memory
bytes. Higher starting counts produce an error. The universal statement
does not specify each failure's error code or final counters. Those are
checked independently for the sampled host runs.

The theorem quantifies over starting CPU counts. The schedule, input,
guest layout, charge ordering, available tracker and memory limits remain
fixed. The constructed dimensions exercise extracted code under the model
and do not establish how the production host chooses those traces.
