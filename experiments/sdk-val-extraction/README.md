# Native SDK Val conversion certificates

This experiment follows the actual blanket `soroban_sdk::IntoVal` and
`FromVal` implementations through `TryFromVal` and the macro-generated
conversion code in `soroban-env-common`. It extends the
[lower-level scalar proofs](../abi-extraction/README.md) with the SDK
traits, `Option` branches, and a typed link to the SDK storage codecs.

Run from a primed checkout with the pinned Charon and Aeneas in
`AENEAS_HOME`, the bridge dependencies built, and the locked crates cached.
The target is native x86_64 Linux with SDK 30.0.0 and env-common 30.0.1.

```sh
work=$(mktemp -d)
for run in first replay; do
  python3 -B experiments/sdk-val-extraction/check.py --controls --out "$work/$run"
  python3 -B experiments/sdk-val-extraction/test_check.py "$work/$run"
done
cmp "$work/first/report.json" "$work/replay/report.json"
```

Each output directory must be fresh. For faster iterations,
`--cargo-target DIR` reuses a trusted local Cargo target. Each run extracts
the Rust bodies again and compiles fresh Lean modules. The checker verifies
source, compiler output, generated Lean and theorem type digests against
[pins.json](pins.json). The negative control switches the extracted U32
encoder's tag to I32 and requires Lean to reject the unchanged theorem.

## What is proved

* The ten [entry points](entry.rs) use public traits with a generic
  environment. [Proof.lean](Proof.lean) quantifies over every translated
  environment dictionary. A separate theorem constructs an inhabitant
  of that dictionary type. The conversions require no host callback.
* For `u32`, `i32`, `bool`, `()`, and `Option<u32>`, the encoder agrees
  with the modeled word for every value. Each decoder is characterized
  for every 64-bit input, including conversion failures. The extracted
  ConversionError conversion produces the Value/UnexpectedType word.
* The five direct wrapper refinements establish agreement of encoded words,
  extracted round trips and SRBL's guest decoder in any modeled frame.
  SDK tag tests can accept noncanonical raw words. The guest decoder
  has additional checks, so agreement with guest admission is claimed
  only for encoded words. In particular, unit checks the Void tag while
  `Option::None` checks the whole Void word.
* The two generic `Option` branch theorems characterize control flow for any
  element conversion, preserving its Rust error and outer Aeneas failure.
  They do not assume the element decoder succeeds.

* `SDKVal.option_refines` lifts an element refinement to the extracted
  option methods when no modeled element encodes to Void. The converse
  restriction on successful extracted encodings is proved by
  `option_requires_nonvoid`. For unit, `option_unit_collision` proves that
  `Some(())` and `None` have identical encodings.
* The composed `Option<u32>` proof uses the extracted Rust entry points.
  The `Option<bool>` and `Option<i32>` specializations use the same extracted
  generic methods with dictionaries assembled from the extracted element
  methods and error instances.

## Bind generated ABI codecs

Run these commands from the repository root with the cached dependencies
described above. The second command builds [Optional.rs](Optional.rs) with
the Stellar CLI, extracts its Wasm interface, then runs the paired check.
The output directory must be fresh. A second argument can specify a trusted
Cargo target cache.

```bash
python3 -B experiments/sdk-val-extraction/test_bind.py
bash experiments/sdk-val-extraction/fixture.sh .srbl/optional-test
```

To use an existing strict run, pass its generated schema directly.

```bash
python3 -B experiments/sdk-val-extraction/bind.py \
  --schema .srbl/strict-example/run/correspondence/0/schema.json \
  --out .srbl/native-bindings
```

The checker independently re-extracts the SDK twice and checks each
generated ABI codec definition against the corresponding imported theorem.
The same definition can serve several slots. `bindings.json` records each
position, its conditional theorem and dependency hashes or its open reason.
An unsupported schema fails generation. A modeled type without an extracted
dictionary stays open. This check takes the supplied schema as an input.
It does not establish contract method dispatch, the use of these dictionaries
by a particular Rust call site, or compiled execution.

## Trust boundary

The checker retains the original Charon artifact. The one naming adjustment
renames the SDK type `soroban_env_common::val::Bool` to `SdkBool` in the
three LLBC name records to avoid a clash with Rust `bool` in Lean. Function
declarations remain byte-for-byte identical after canonical serialization.
The checker pins both versions. Charon specializes default methods through
`--duplicate-defaulted-methods`. Aeneas generates only Types and Funs,
without external templates or handwritten Val functions.

The results rely on the compiler, Charon and Aeneas extraction, Aeneas's
core Rust library models, and Lean with the project's standard axiom policy.
They are specific to these versions, source digests, native target, and
features. Wasm compilation, deployed artifacts, costs, and production host
import equivalence remain open. No contract endpoint inherits these results
without a separate proof that it uses the corresponding implementations.

The shared binder also supports `--address` for the separate
[Wasm-target Address proof](../sdk-address-extraction/README.md).
Its evidence covers direct Address positions only.
