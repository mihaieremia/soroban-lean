# Per-crate SDK shim names

## Problem

Charon uses the defining Rust package's crate identity in item paths. Every audit crate currently
depends directly on the package `soroban-sdk-aeneas-shim`, so independently generated Lean files
all declare externals such as `soroban_sdk_aeneas_shim.Env`. Importing two such extractions in one
Lean environment then redeclares the same constants. Aeneas' `-namespace` and `-subdir` options
separate generated local declarations and module filenames, but they do not rename external Rust
items.

The pinned Charon release has item selection options but no output name-mapping option. Adding a
Charon mapping pass would solve the problem centrally, but it would add a custom LLBC/toolchain
transformation that every extraction must pin and audit.

## Proposed wrapper manifest

Generate one tiny Cargo package per audited crate. Its package name is unique and stable, while its
library target points at the existing shim source:

```toml
[package]
name = "my_contract_soroban_sdk_aeneas_shim"
version = "0.1.0"
edition = "2021"
publish = false

[lib]
path = "/path/to/soroban-sdk-aeneas-shim/src/lib.rs"

[dependencies]
soroban-sdk-aeneas-macros = { path = "/path/to/soroban-sdk-aeneas-macros" }
```

The audit crate keeps the source-level dependency name expected by contract code but selects the
generated package:

```toml
[dependencies]
soroban-sdk = { package = "my_contract_soroban_sdk_aeneas_shim", path = "../generated-shim" }
```

This compiles the same reviewed shim source under a different rustc crate identity; it is not a
`pub use` facade. Re-exporting the original package would leave each item's defining `DefId` in
`soroban_sdk_aeneas_shim` and would not change the Lean names. The manifest-only wrapper avoids a
source copy and makes Charon emit names such as `my_contract_soroban_sdk_aeneas_shim.Env`.

`srbl init` can generate this manifest beside each audit `Cargo.toml`. The package suffix should be
derived from the audit module/package plus a short stable hash of its canonical project identity,
then checked for Cargo-name and normalized Rust-identifier collisions. Provenance should record the
wrapper manifest and the shared shim source digest. Aeneas should additionally receive distinct
`-namespace` and `-subdir` values for each extraction so their local definitions and files do not
collide.

## Prototype

`rust/per-crate-shim-fixture` contains two audit crates and two wrapper manifests. Both wrappers
point at the single checked-in shim `src/lib.rs`, but use package names
`fixture-a-soroban-sdk-aeneas-shim` and `fixture-b-soroban-sdk-aeneas-shim`.

With the pinned tools available, run:

```sh
AENEAS_HOME=/path/to/aeneas-release python3 scripts/check_per_crate_shim.py
```

The check runs Charon and Aeneas for both audit crates, verifies that their external types are
`fixture_a_soroban_sdk_aeneas_shim.Env` and `fixture_b_soroban_sdk_aeneas_shim.Env`, and asks Lean
to import both generated `Funs` modules and use both functions in one file. It runs offline.

## Limitations and follow-up

- This is a manifest/prototype, not yet integrated into `srbl init`; existing CLI code and model
  binding rules still assume the fixed `soroban_sdk_aeneas_shim` prefix.
- Any package-name-sensitive `cfg` or build script in the shim would run once per wrapper. The
  current shim has no build script and the prototype compiles the two wrappers from one source.
- Cargo normalizes `-` to `_` in Rust/Lean paths. The generator must reject normalized-name
  collisions and keep names short enough for practical generated declarations.
- The macro package remains shared. If future proc-macro output contains runtime references to its
  own crate, those externals need the same treatment or an explicit shared model.
- A native Charon name-remapping option would remove the wrapper packages, but must consistently
  rewrite types, functions, trait instances, diagnostics and serialized LLBC provenance before it
  is a safer replacement.
