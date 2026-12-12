# Development qualification

**Release remains pending.** These local checks used Linux x86_64, separate build directories and virtual environments, and shared dependency caches. Use the exact wheel SHA-256 to distinguish development builds. A technical pass carries no reviewer approval. Neither these results nor the upstream examples establish deployment identity.

## Latest measurements

The [manual matrix](https://github.com/mihaieremia/soroban-lean/actions/runs/49025622417)
passed at `b8d10ec` on the default branch. Ubuntu 24.04 and macOS 15 each
ran 55 portable tests and four compatibility checks twice. Both produced
the same wheel digest as the local build. Ubuntu ran 66 installed tests
with the authenticated provider skipped, refuted all 12 seeded arithmetic
cases, checked the restricted fee export and replayed both locally built
bundles. Its archived inputs differed from the developer's packet.
Matching the two original archives across machines remains pending.

The [next candidate](NEXT.md#candidate-results) has a separate local
[measurement record](status/Next.json). Its wheel has additional commands
and tests. The hosted results above apply to the merged revision only.

## Earlier wheel evidence

### Hosted compatibility checks

The [Linux and macOS matrix](https://github.com/mihaieremia/soroban-lean/actions/runs/49021790897)
at `6eb88e8` passed two rounds of 55 portable tests and four compatibility
checks per operating system. The previous macOS run exposed inconsistent
handling of temporary directories reached through symlinks. The fix resolves
the project root before comparing paths. Full extraction and artifact proofs
remain Linux-only in this workflow.

### Reproducible development wheel

The [rebuild record](status/Rebuild.json) identifies the clean wheel by SHA-256.
The earlier `0d204aa2…` wheel included a stale Python bytecode file from
`cli/build/lib`. The current builder stages files in a new temporary directory
and normalizes permissions on the copies. The 34 shared payload files matched byte
for byte. The archive index changed to reflect the removed file. Historical checks
below retain the wheel hash they actually used.

To repeat the build on Linux, use the complete committed checkout with GNU
patch, Python 3.12 and the recorded setuptools version. Use the same timestamp
for both archives. The script compares a local build with an archived checkout
containing deliberate stale output and a different starter file mode.

```bash
SOURCE_DATE_EPOCH=1797105261 bash scripts/compat/wheel.sh "$(mktemp -d)/wheels"
```

On same-repository pull requests, the [wheel workflow](../../.github/workflows/qualify.yml) repeats portable checks on Linux and macOS with read-only permissions. Full Linux proof and certificate checks require manual dispatch from the default branch. The workflow uses the commit time by default. A different timestamp,
backend or platform can produce a different archive hash. The fixed timestamp
above identifies this comparison run.

### Earlier runs and compatibility

The [Linux matrix](status/G2.json) identifies each development build and the changed Python modules between them. The 11 baseline attempts covered cold and warm runs of fee, storage and counters plus five expected negative results. The 63 stages include a deliberately failing build. All outcomes matched the frozen baseline. The [compatibility checks](status/G2.json) include public Lean declarations, Rust, consumers, templates, scaffold and bridge tests. The final wheel passed 65 of 66 integrated tests. The only skip required an authenticated provider. All three property checks also matched the earlier comparison on this wheel.

The [installed test runner](../../scripts/compat/installed.py) loads tests by file so the checkout cannot shadow the installed CLI. After installing the wheel in a separate environment, run these commands from the repository root using its Python executable. The full command needs the five pinned Cargo locks and primed Lean projects from [manual qualification](../../.github/workflows/qualify.yml).

```bash
"$CONSUMER" -I scripts/compat/installed.py --portable
"$CONSUMER" -I scripts/compat/installed.py
```

Both local portable passes ran 55 tests without the example and Lean verdict suites. The full Linux pass ran 66 tests and allowed only the authenticated provider skip. An empty suite and an unexpected skip each failed the runner. A network-disabled Linux container also ran the full suite using the earlier smoke step. The expanded portable step ran separately on Linux. See [fee timing measurements](DEMO.md#time-to-first-result) for five fresh and cached pairs.

The [compiled matrix](status/G3.json) records the artifact supplied before the build. When a test replaced mismatched input bytes during the build, the CLI returned 4 and kept the export open. The pinned restricted check returned 0 under technical policy. Offline bundle replay reran the verifier and reproduced the full unsigned review draft. [The demos](status/Demos.json) also passed from outside the repository. The counter demo initially failed when reading assumptions from the CLI summary. It now reads the complete suite report.
[Isolated runs](status/Isolated.json) reproduced both bundles with fresh home directories, no network and the same host kernel. An explicit Rustup override correctly invalidated both build identities. See the [replay instructions](../tutorials/offline-bundle.md#isolated-linux-replay).

The [arithmetic panel](../../benchmarks/evals/README.md) recorded [14 expected outcomes](status/Arithmetic.json). All 12 seeded incorrect implementations passed the sample tests and failed the exact proof. Separate Lean proofs refuted all 12 claims on the extracted models. The unchanged implementation with an unfinished proof remained open.

## External properties

Each row requires a checked proposition on an extracted computation or its stated adaptation plus a separate test on the pinned artifact. The [first run](status/Panel.json) and [comparison](status/Comparison.json) record the actual counts, excluded exports, durations and assumptions. All cases needed custom bindings. Setup and manual editing time were not isolated from development time. The times below include contention with other builds and do not measure throughput.

| Selected property | Exports considered | First run | Repeat | Limit |
|---|---:|---:|---:|---|
| [Increment](../../benchmarks/external/increment/README.md) returns and stores the successor | 1 of 1 | 137.729 s | 262.065 s | Live typed slot or absence, representable successor, modeled host |
| [Capped](../../benchmarks/external/capped/README.md) successful mint respects the cap | 1 of 12 | 225.621 s | 453.536 s | Initialized cap, adapted panics and successful continuation. The rule excludes other writers |
| [Governor](../../benchmarks/external/governor/README.md) returns eight settings and preserves the stored value | 1 of 12 | 275.169 s | 144.798 s | Typed decoder and modeled read-only host |

Three of three technical checks passed and matched on repeat, including seven theorem types. Twenty-two other endpoints are explicitly outside this panel. A [different worker](status/E3.json) reran the individual checks on the same host. Independently accepted properties remain **0 of 3**. The historical 193-endpoint translation benchmark has a different purpose and denominator.

## Additional public project trials

The [project evidence](status/Projects.json) identifies the committed snapshots and assumptions. These trials use the repositories selected by the user. Maintainer approval, independent clean-machine replay and measured onboarding costs remain outstanding.

- [Blend v2](../../benchmarks/recheck/README.md) reproduced three amount-guard and ten reserve-conversion statement locks on regenerated helpers. Two projected backstop statements cover a successful draw and rollback after transfer shortfall. The Wasm fixture checks two withdrawals and overdraw. The [factory trial](../../benchmarks/recheck/factory/README.md) observed two members and one unrelated address. The membership check is sampled. Constructor and deploy extraction require adapters.
- [Comet](../../benchmarks/recheck/comet/README.md) proved a live typed swap fee read and modeled slot preservation. A changed key failed. The upstream factory test ran against the optimized pool. Rust 1.86.0 translated 10 of 33 scanned endpoints and left 23 requiring adapters. The proof assumes successful reads, decoding and the extraction adaptation. Initialization and pricing are outside its scope.
- [rs-lending-xlm](../../benchmarks/recheck/lending/README.md) passed ten stages for one successful modeled settlement, with a native controller and a separate regression using pool and position NFT Wasm. The [original pilot](../../cli/pilots/net-settlement.json) lacks its required Lean module and regression in the public commit. Local untracked files were excluded. The two-step claim remains open.

## Compiled results

The [fee checker](../../experiments/wasm/README.md) checks a 1,323-byte module under a restricted protocol 28 interpretation. Its claim covers all canonical u32 pairs, exact returned vector, conservation, application state and stack restoration. The [Increment checker](../../experiments/wasm/increment/README.md) checks a 570-byte module under a restricted protocol 30 interpretation. It covers the successful successor, committed counter, modeled lifetime changes, overflow, the specified malformed tag and failed imports with rollback. See [the seven Increment statement digests and negative controls](status/F4.json).

Both checkers trust their pinned tools and staging code. The relation between the local interpreters and the production host, actual metering and deployed identities remains unproved. The stronger resource-bound goal stays separate. Recheck the [restricted bundle](../tutorials/offline-bundle.md) against the original bytes. An ordinary source proof or sample test cannot satisfy an export request.

## Release checklist

- [x] Run installed Linux checks, repeat the original baseline, preserve old consumers, review exclusions and exercise both artifact checkers locally.
- [x] Preserve failures and negative controls, rerun from fresh directories, and keep the original statement locks.
- [ ] Repeat the source and compiled bundle checks on an independently provisioned computer. Compare inputs, goals, byte digests, assumptions and observed outputs.
- [ ] Have independent reviewers assess the external properties and the compiled semantics. Obtain a dated maintainer decision for the selected business property, including the actual build, domain and exclusions.
- [x] Run the [manual workflow](../../.github/workflows/qualify.yml) from the trusted default branch at `b8d10ec`.
- [ ] Repeat qualification on the selected release revision. The macOS job covers installation and CLI compatibility. Full macOS verification still needs a qualified extractor and platform replay.
- [ ] Qualify the source release before the artifact release. Keep release approval distinct from permission to publish.

Run `python3 scripts/compat/ledger.py` to verify the evidence paths and SHA-256 values against the [ledger](ledger.json). This consistency check never reruns a proof.
