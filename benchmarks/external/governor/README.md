# Script3 settings query

Start from the [frozen panel](../../registry/README.md) with both build products from the Rust 1.81.0 release build. Set SRBL_BIN to the installed wheel command. Prime the Cargo cache for both the release and current stable Rust, including dev dependencies. The release and extraction toolchains can use different registry cache directories. Prime the fee Lake workspace.

```bash
python3 benchmarks/external/governor/run.py --panel .srbl/panel/frozen --out .srbl/settings
```

The runner checks the source archive, both Wasm digests and the ABI. It materializes a fresh workspace from the archive and supplies the exact votes dependency. The wheel's pinned Charon and Aeneas tools follow the SDK dispatcher to the trait method, then isolate that method, its getter, key and eight-field type. The harness requires an exact digest of the selected declarations and a fixed Lean type. All three extracted definitions are compiled verbatim with local bindings. The script keeps full extraction output, flags, mapping, generated Lean, audit and observation logs.

## Scope for independent review

The proof requires an initialized live instance. Every successful modeled query returns all eight specified fields. The SDK model treats the instance as an immutable lookup function on typed data. Preserving its value is an assumption of that read interface. A second elaboration of the same extracted body threads the entire modeled state through StateT. The committed theorem checks the final state and agreement with the return-only interpretation. It does not derive noninterference from the host implementation. Raw XDR, malformed values, expiration, budget and unrelated governance operations remain outside the theorem.

The initial whole-crate translation failed on an unrelated settings validator. The scoped extraction also encountered an unsupported reference to a macro-generated field-name table. We retain the actual settings struct and model its conversion dictionary explicitly. Unrelated trait methods and the codec implementation stay opaque. For extraction only, the older ethnum constructor requires the existing compatibility override and the older curve library uses its serial backend. These decisions require review. The optimized or unoptimized attributes of the original release are fixed by the panel. None of these extraction settings applies to the Wasm under test.

The Wasm harness uses the SDK 28 test host on the pinned SDK 20 artifact. It initializes one valid configuration and reads every field twice with distinct values and checks the actual Settings instance slot before and after each call. The sample is separate from the universal statement about the extracted query. Independent approval remains pending.
