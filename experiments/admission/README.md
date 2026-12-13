# Raw Soroban value admission

Run from the repository root with the pinned Charon and Aeneas executables in
`AENEAS_HOME`, cached Cargo dependencies and the local Lean bridge available.
Choose a fresh output directory.

```sh
python3 -B experiments/admission/check.py --out .srbl/admission-replay
```

For soroban-env-common 30.0.0 and 30.0.1, the runner extracts the Rust
`Val::from_payload(word).is_good()` call and checks the origins and structured
bodies of its validation functions. It checks hashes for the normalized MIR,
partial translation, repaired translation, native observations, proof sources
and theorem types. A report is written only after both versions pass.

* `Adm.correct` covers every 64-bit word. For immediates the result equals
  success of the Lean decoder. For objects it checks that the minor field is
  zero. This includes the reserved tags, error kind and code constraints,
  symbol length and padding checks.
* `Adm.admission` characterizes success for any modeled frame. It requires both
  the extracted format check and successful translation and checking of the
  resulting value. A well-formed object word can still fail handle lookup.

Aeneas cannot translate the guarded enum transmute. Only the pinned single
diagnostic and partial file are accepted. The replacement uses the extracted
discriminants. `AdmissionNative.correct` checks the resulting tag table against
all 256 bytes observed through the native Rust probe. The correspondence of
that probe to the conversion in Rust is trusted, as are extraction, the build
and Aeneas scalar semantics. A changed target or feature set requires new
evidence. The result does not prove decoded payload equality, exact error
selection, production frame resolution, Wasm compilation or any whole host
import. It adds zero to the count of universally proved imports.
