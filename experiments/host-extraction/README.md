# Extracting production ledger deadlines

The [Rust entry points](ledger.rs) call two methods of the production
`soroban-env-host = 30.0.1` dependency. Charon follows the calls into the
dependency and translates the bodies of both `LedgerInfo` methods in
`src/ledger_info.rs` and the XDR durability type. Aeneas generates the Lean
definitions used directly by the [proofs](Deadline.lean). Neither Rust
method is copied into the wrapper.

Run from the repository root with the pinned Aeneas and Charon binaries in
`AENEAS_HOME`, the bridge dependencies built and the protocol 30 Cargo
dependencies in the local cache. The checked extraction uses Linux x86‑64
and the host's default features. Each run requires a fresh output directory.

```sh
work=$(mktemp -d)
python3 experiments/host-extraction/test_check.py
python3 experiments/host-extraction/check.py --out "$work/a"
python3 experiments/host-extraction/check.py --out "$work/b"
cmp "$work/a/report.json" "$work/b/report.json"
```

The runner checks the locked Cargo inputs, crate source digests, nonlocal
method spans and structured bodies. It pins the whole LLBC document except
the two output path options, the generated Lean source and the elaborated
types of all six theorems. The proof audit traverses the dependencies of
the claims and permits only Lean's three standard axioms.

- `max_checked` and `min_checked` cover all field values, including TTL zero,
  overflow, and both XDR durability variants.
- `max_getter` relates the extracted result to the decoded getter with
  matching ledger fields and the modeled overflow classification.
- `import_success` and `import_error` relate that result to the guest word,
  out-of-budget outcomes and internal errors in the Lean model of import
  `x.8`.
- `sdk_from_extraction` proves the modeled SDK ledger and storage TTL
  results given an extracted successful deadline and sufficient budget.

The trusted boundary includes Rust compilation, Charon, Aeneas and its
scalar operation semantics. Only the two pure deadline methods are
extracted. Host state access, the outer error conversion, metering,
dispatch, guest encoding and SDK calls remain modeled. These proofs do
not establish full production equivalence of the import.
