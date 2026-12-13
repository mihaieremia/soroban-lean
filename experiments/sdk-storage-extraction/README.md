# SDK storage setter extraction

This isolated check covers dispatch through the native Soroban SDK 30.0.0 setters.
The three functions in `entry.rs` call the actual SDK using generic conversion
dictionaries. Charon must return nonlocal structured bodies from
`storage.rs` for `Storage::set` (196), `Persistent::set` (352),
`Temporary::set` (474), `Instance::set` (563) and from `unwrap.rs` for
`unwrap_infallible` (69). Aeneas generates the Lean definitions used directly by
`Setter.lean`. The checker only supplies external bindings via the templates.

## Offline replay

Use the repository's prepared Lean and Aeneas bridge dependencies, cached
Cargo crates for `experiments/strict/contract.lock`, and the Aeneas and Charon
binaries identified in `pins.json` in `$AENEAS_HOME`. Run from the repository root
on x86_64 Linux with a fresh output directory.

```bash
python3 -B experiments/sdk-storage-extraction/test_check.py
python3 -B experiments/sdk-storage-extraction/check.py \
  --out .srbl/sdk-setter-1 --controls
```

By default Cargo builds in the new output directory. To reuse a trusted local
cache supply `--cargo-target PATH`. The checker verifies source pins, normalized
LLBC (excluding only output paths), generated Lean files, external models and
ten elaborated theorem types. Lean audits the proof module for nonstandard
axioms. With `--controls` a second build changes persistent dispatch to
temporary, and the proof must fail with a type mismatch. The report is
written only after every requested check succeeds. Repeating the check with
another fresh output path and the same options yields comparable `report.json`
files.

## Exact scope

* `dispatch_all` proves the extracted Aeneas result for arbitrary key and
  value conversion dictionaries and an arbitrary put callback. It specifies
  sequenced conversions and the durability argument. `key_error`,
  `value_error` and `exact_call` specialize this to errors and successful
  conversions.
* Aeneas erases mutation behind shared references. The binding therefore
  interprets the environment as a callback on decoded key, value and
  durability. The only external function is `put_contract_data`. Its
  successful void return maps to unit. Other abstract types interpreted as
  unit are listed in the report. The witness used for codec dictionaries
  supplies placeholders for unused environment methods.
* `observe_set` requires conversions agreeing with the cell's codecs.
  `codec_set` supplies such dictionaries. For a single modeled transaction,
  `exact_observation` identifies the result and post-state by quantifying
  over every observer. `success` gives readback and preservation at distinct
  slots. `rollback` gives preservation of the store and contract TTL on error.
  This interpretation supplies the ledger transition externally.
* The compiler, translation chain, Aeneas result semantics, local build
  environment and model dependencies are trusted. Production conversion
  implementations, real host execution and metering, native to Wasm
  correspondence and composed contract transactions remain open.
  This experiment contributes no complete production host import certificate.
