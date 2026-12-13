# Wasmi trap payload transport

From the repository root, use a fresh output directory with cached dependencies,
the pinned Rust toolchain, Charon in `AENEAS_HOME` and the local Aeneas Lean bridge.

```sh
python3 -B experiments/universal/trap/check.py --out .srbl/x3-trap
python3 -B experiments/universal/trap/controls.py .srbl/x3-trap
```

## Boundary

The callback produces a trap by converting a HostError. For a body failure
this is the escalated HostError, which can later be superseded by a caller or
refill failure. This component begins at the error selected for conversion.
The initial callback boundary and complete import criteria are in
[BOUNDARY.md](../BOUNDARY.md).

The runner adds a direct edge to the existing locked soroban-wasmi 29.0.0
dependency and verifies equality of all registry dependency features against
the host30 manifest. Charon extracts the wrappers, wasmi_core 0.13.0,
soroban-wasmi, the downcast-rs 1.2.1 macro expansion and the relevant
standard-library branches. It binds the requested target and erased source
type to the same trait implementation in soroban-env-host 30.0.1 vm.rs:46.
The entire LLBC is pinned apart from the two output path options.

The projection checks the Host variant, boxing, both TaggedTrap payload
layouts, the Wasmi error variant, the instruction and host probes, the dynamic
vtable slots and both type checks. Lean executes the resulting operation list
using a dependent pair to represent a concrete type and its full owned value.
The proofs hold for arbitrary type families. A matching type returns the
entire payload including any attached information. Another type is rejected
before the inner unwrap. A mismatch and a panic have distinct outcomes.

The caller lies outside the dispatch callback. For additional evidence,
`capture.sh` requests a MIR dump when Cargo compiles the original host crate.
The runner hashes the entire compiled `Vm::metered_func_call` body, normalizing
only registry paths. It checks the post-`Func::call` store borrow, fuel return,
trap probe and successful downcast edges. It also checks the moved return
payload and extracts the diagnostic string and argument order. The Lean
caller theorem allows both settlement operations to fail with changed state.
On success it returns the recovered error and the state produced by logging
the function symbol and error word.

## Limits

Charon cannot directly resolve the private caller in this toolchain, and
Aeneas rejects the generated DropEmptyBox operation. This is a trusted,
specialized projection of pinned LLBC and rustc MIR, with no claim of general
MIR soundness. It assumes valid Rust values, successful allocation, ordinary
ownership and destruction, correct vtable dispatch and TypeId equality
reflecting concrete type identity. Type-indexed transport models the checked
Box conversion. Unsafe pointer and allocator implementations remain trusted.
The projection excludes unwinding. It checks the tagging functions and
the two possible tag layouts without establishing full engine routing
from the callback through the interpreter. It treats store borrowing, fuel
settlement, error conversion on settlement failure and diagnostic side effects
as adapters. No universal import certificate is issued.

The separate native probe checks 105 inputs across the XDR error type and
code table and contract boundary codes, plus a foreign host error,
exit, message and instruction trap. These finite checks are not part of
the universal proof. Negative controls mutate the reason, vtable, caller
branches, downcast type, moved error and diagnostic arguments.
