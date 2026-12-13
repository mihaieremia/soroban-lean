# Extract scalar Val conversions

The [Rust entry points](abi.rs) call the registry versions of
`soroban-env-common`. Charon follows the calls into the dependency, including
the macro-generated `TryFrom` methods. Aeneas translates those bodies, and
[Conversion.lean](Conversion.lean) checks them against SRBL.

Run at the repository root with the pinned Charon and Aeneas executables in
`AENEAS_HOME`, the bridge dependencies built, and the locked crates cached.
Each output directory must be new.

```sh
work=$(mktemp -d)
python3 experiments/abi-extraction/test_check.py
python3 experiments/abi-extraction/check.py --out "$work/a"
python3 experiments/abi-extraction/check.py --out "$work/b"
cmp "$work/a/report.json" "$work/b/report.json"
```

The check runs Linux default-feature builds with separate locks for 30.0.0
and 30.0.1. The latter is the dependency version in the production host
fixture. The four Rust source files have identical hashes for both versions.
Each extraction has its own MIR and generated-source pins. Only Charon's
destination path options are excluded from the MIR hash. The runner verifies
the originating crate, method spans, macro definition spans and structured
bodies before translation.

Charon's `--duplicate-defaulted-methods` specializes the trait defaults for
the concrete conversion implementations. The raw Lean output uses
`soroban_env_common.val.Bool` for the Rust wrapper, which shadows Lean's
builtin `Bool` inside that namespace. The runner renames exactly five
qualified references to `soroban_env_common.val.BoolVal` and checks both
the raw and renamed files against independent digests. It retains both
files for review. The theorem statements are also pinned.

## Scope of the proofs

- The U32 and I32 encoders agree with the exact 64-bit guest words for all
  input bits. Boolean and void encoders agree with the model.
- The U32, I32 and boolean decoders agree with the model on every 64-bit
  word, including tags that return a conversion error. The extracted void
  predicate compares the entire word.
- For words produced by the extracted encoders, the SDK model accepts the
  same values in any guest frame. The extracted decoders round-trip.
- The modeled `x.8` ledger getter returns the same word as the extracted
  U32 packer when the deadline succeeds and modeled charges fit.

Rust's scalar `TryFrom` conversions inspect tags. VM admission also checks
reserved bits. These theorems do not establish production admission, dispatch,
metering, arbitrary feature combinations, or general SDK source equivalence.
The compiler extraction and Aeneas scalar semantics remain trusted.
