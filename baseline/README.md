# Compatibility with 7a4cc40

These fixtures describe observable behavior before the CLI and import refactors.
They complement functional tests. Fingerprints measure change, not semantic equivalence.
Do not regenerate a fingerprint as a side effect of testing.

Run from the root with the toolchain in cli/compatibility.json and the installed
wheel selected by SRBL_BIN. Prime Lake dependencies as in the workflows. The live
scan also needs the example Cargo lockfiles produced by the example builds.

```bash
python3 scripts/test_public.py
python3 scripts/compat/consumers.py
python3 scripts/compat/lean.py
python3 scripts/compat/templates.py
python3 scripts/compat/rust.py --scan
python3 scripts/compat/cli.py
python3 scaffold/test_scaffold.py
SRBL_E2E=1 python3 -m unittest discover -s cli -v
```

- **Lean** — Exported name and elaborated type digests per module, historical
  imports, axiom sets, tactic and instance fixtures. Use lean_timings.py to time
  a fresh project build and a warm build against primed dependencies.
- **CLI** — Original commands, required options, provider choices, scaffold
  layout and failure cases. Test the wheel separately from the source checkout.
- **Consumers** — Each claim digest covers the complete manifest entry and its
  associated locked types. Assumptions are shared per project. These checks
  preserve old properties while allowing additional ones. The standalone
  examples and scaffold builds check independent Lean consumers.
- **Rust** — Compare public rustdoc signatures using the recorded compiler.
  A change in the renderer or standard library can require manual comparison.
  Live scans check which calls remain opaque. They do not prove SDK equivalence.

The lending suite depends on a separate project. Its manifest, mappings and
locked claims are checked here. Run it on a matching consumer checkout with
`srbl suite --workspace PATH --manifest cli/pilots/net-settlement.json --out NEW_DIR`.
Keep local runs on modified consumers separate from pinned release evidence.
