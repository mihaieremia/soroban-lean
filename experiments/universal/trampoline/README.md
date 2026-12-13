# x.3 guest trampoline

Run from the root with a fresh output directory and the dispatch runner's
registration.llbc. For example, after running dispatch into .srbl/x3-dispatch,

```sh
python3 -B experiments/universal/trampoline/check.py \
  --dispatch .srbl/x3-dispatch --out .srbl/x3-trampoline
```

The runner verifies the normalized registration LLBC against the dispatch
pins and reuses its closure traversal. It resolves the callback signature
as Caller<Host> → Result<(i64,), Trap>. This selects Wasmi's caller-aware
IntoFunc and fallible **tuple** WasmRet implementations. The caller argument
is supplied by the engine. There are zero guest parameters and one result.
The script resolves the original locked dependencies with offline Cargo.
It checks file hashes and ordered source fragments and emits Wrapped.lean.
The guest instance selection and failure cleanup flags are extracted from
the source, while the two absent protocol bounds are enforced by the
registration recognizer. The runner compiles both modules, audits axioms,
and checks the elaborated types of eight claims against pins.json.

## Scope of the theorems

* Minimal registration consults the symbol set. Maximal registration
  visits every entry. The protocol check is separate and runs before
  instantiation. This entry contributes no protocol restriction for any
  ledger or module version. Other imports can still prevent instantiation.
* X3Trampoline.resolve observes the x.3 slot. The linked theorem preserves
  the callback when requested on a vacant slot with signature [] → [i64].
  Other theorems cover a mismatched type, occupied slot and omitted symbol.
  Failures identify the local reason only, before host error conversion.
* X3Trampoline.invoke covers Stack::call_host_impl on the guest path.
  Its callback can be instantiated with
  `fun c s => (CallbackOperands.generated o c s).result`. The caller
  adapter receives the store context and a present guest instance.
  The live stack is oldest first. With space for one more word, success
  appends exactly the returned bit pattern and a callback trap restores
  the original live prefix. Both expose the callback post-state. If full,
  reserve fails before the callback and both visible states stay unchanged.
* The runner mutates the source in memory after checking pins. Replacing
  the guest instance with None and removing the trap drop must break the
  corresponding Lean proofs. Reversing the import signature comparison
  must fail source recognition.

## Trust boundary

The Lean claims concern a specialized source projection. Charon, LLBC
decoding, Rust pattern recognition, macro and trait specialization, and
the mapping from recognized operations to Lean remain trusted. The
recognizer is not a Rust semantics proof. The callback and concrete caller
adapter are parameters. This assumes correct interning, handle allocation
and lookup, type deduplication, context reborrowing, bit-preserving i64
conversion, valid representable stack limits, and successful allocation.
Only live stack words are observed, excluding unused capacity. Outer frame
execution, resumable trap tagging, root calls, metering and transactional
rollback require separate proofs. No full import credit.
