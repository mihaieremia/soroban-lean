# srbl 0.2.0rc1

Historical release candidate · 12 December 2026 · CLI source `3b483d2` · baseline `7a4cc40`

For later development builds, see [qualification and current limits](verification/QUALIFICATION.md).

The supported release claim is repeatable checking of specified properties of Lean models and supported Rust extractions. The release includes independent Wasm regressions and an opt-in checked fee arithmetic fragment. General deployed-Wasm equivalence remains open.

## Install and migrate

Install the wheel in a fresh Python 3.10+ environment with `python3 -m pip install --no-deps ./srbl-0.2.0rc1-py3-none-any.whl`. Keep a compatible checkout for the bridge and shims. Use the [version matrix](../cli/compatibility.json) and [setup instructions](../cli/README.md). Nothing is published by this release procedure.

- Existing v1 manifests, reports and statement locks continue to work. All ten previous commands remain available. The new `plan` command, independent signatures and strict review are opt-in. The supported integration boundary is the console command and its files. Internal Python helpers moved into `srbl_core`.
- Model-only projects can use `srbl init --template`. The legacy generator forwards to that initializer. Use a fresh target because it preserves existing files. The original example shell commands now run the canonical verifier in addition to their extra Cargo checks.
- Review `evidence.json` before requiring `--review`. Verify with the same tool versions and dependency inputs in CI. Changes to implementation files, including edits to tests in those files, can require a new evidence review even if the theorem lock stays valid. Keep the approved review separate from freshly generated evidence.
- Old lock files need no mass regeneration. For new claims review their independent propositions before attempting tactics. The planner makes suggestions and never changes the project's proof, manifest or lock.

## Minimal consumer CI

After installing the pinned tools, checkout and wheel in a job, use the consumer's own manifest and reviewed file. Use a new directory per run. Preserve reports, evidence and logs on failure.

```bash
srbl doctor --manifest srbl.json --json
srbl verify --manifest srbl.json --require-coverage \
  --review reviewed.json --out "$RUNNER_TEMP/srbl-review" --json
```

[The repository workflow](../.github/workflows/srbl.yml) exercises wheel installation, generation and consumer fixtures. A clean consumer does not need a provider login. The external lending pilot requires its separate workspace.

## Execution record

| Packets | Outcome |
|---|---|
| 01–04 | [Compatibility baselines](../baseline/README.md) for all 83 Lean modules, five Rust crates, ten commands, existing consumer mappings and locks. Libraries and all three generated starters compiled. |
| 05–08 | Narrowed bridge imports, retained aggregate exports, shared stage accounting, related the vault previews to the canonical model and consolidated SDK token method declarations. All 15 example feature selections compiled. |
| 09–12 | Unified model initialization, shipped templates inside the wheel, reduced example runners to wrappers, separated Python responsibilities, and added CI checks. The old audit now carries its revision. |
| 13–17 | Added evidence review, independent proposition checks, exact fees and rounded quotes, two-key frame and rollback proofs, attributed plans, and checked local tactic repair. Both generated proposition templates matched the existing proof types. Replacing either with True was rejected before locking. |
| 18 | Two fresh consumer repositories checked two clean Git revisions each. Second revisions added a native boundary test without changing the registered properties. A synthetic strict-review fixture accepted matching inputs and rejected the previous revision's Rust file. |
| 19–21 | [Model matrix](MODEL_COVERAGE.md), 19 XDR and 19 SHA-256 reference results, two live Wasm contracts with five model theorems, and an extracted local quote related to the OpenZeppelin model. The lending suite passed on an isolated copy of locally modified sources, separate from pinned release evidence. |
| 22 | [Compiled fragment](COMPILED_EVIDENCE.md) checked on Rust 1.100.1. Decoder refinement, full control flow, memory, host effects, budgets and deployment correspondence remain outside the result. |
| 23–24 | [External translation benchmark](../benchmarks/README.md), installed CLI tests, candidate wheel and migration guidance. No package upload, tag or remote push. |

## Cost and reproducibility

The cleanup checkpoint `d326c46` removed a net 136 lines from the CLI implementation and templates, Rust bridge, scaffold and example runners. The final candidate adds a net 246 lines over baseline across that same scope with planning, signature and evidence support. The whole repository grew because of the compatibility fixtures, proof examples, documentation and tests. The minimal storage consumer now imports zero OpenZeppelin modules, down from ten.

Three paired project builds with third-party dependencies already primed gave these median seconds on the same shared host. The cleanup improved dependency isolation. These measurements do not show a build speedup.

| Library | Fresh before | Fresh after | Warm before | Warm after |
|---|---:|---:|---:|---:|
| Core | 67.68 | 68.85 | 0.15 | 0.15 |
| Bridge | 28.91 | 29.59 | 1.82 | 2.00 |

Run `python3 scripts/compat/onboard.py --out /new/path` with SRBL_BIN set to the absolute wheel-installed executable, the bridge dependencies primed, and the pinned tools available. It starts with the Rust sources and Wasm tests, regenerates Lean and supplies the existing reviewed proof and binding templates. The fee path also checks a local tactic against its planned signature. The original measurements were 175.09 and 10.06 seconds for the fee project, and 161.80 and 12.83 seconds for storage, for the first and second revisions respectively. Caches and other jobs affect these numbers.

Onboarding reused the example requirements, Rust audit configuration, external bindings, proof skeleton or full proof, and original reviewed locks. Those choices require project-specific work for a new contract. No independent human review duration was measured. Live provider access was skipped. The CI definitions were checked locally, without running a hosted workflow.

The installed-wheel run passed 29 out of 30 tests with the live provider test skipped. Four separate wheel compatibility checks passed. All four supplied mutation evaluations reached the expected proof failures and checked their counterexamples. These cases are curated regression fixtures.
