# Verification program

[Qualification](QUALIFICATION.md) · [Immutable registry](backlog.json) · [Task ledger](ledger.json) · [Runs](status/)

The ledger inherits its top-level base unless overridden per task. Each evidence record identifies commands, results and hashes. Task acceptance records engineering tests only. A null reviewer means no independent sign-off. Keep release qualification separate.

## A1 · roadmap.kiXD

Initial checkout was clean. Comparing the planning revision with the ledger base showed changes in benchmarks/README.md, benchmarks/translate.py, docs/RELEASE.md, docs/VERIFICATION_PLAN.md and examples/storage-contract/additional/requirements.json. Retain the 193-endpoint series separately from the property panel. Reuse the consumer runner, statement locks and existing v1 stages. The fee, storage, quote and two-counter examples are local. The adjacent lending snapshot has local changes and earns no release credit. Partner intake remains pending.

Use the [matrix](../../cli/compatibility.json) and [Linux setup](../../.github/workflows/srbl.yml). This x86_64 Linux run uses Rust 1.100.1 for the compiled fixture, versus CI 1.100.0. No macOS result. The handoff checks confirmed the three saved cases and both fee digests. The baseline wheel rejected the proposed check command with exit 2 and no JSON. This is the initial failing export-policy test. The fee source proof passed and evidence requires review.

## Run the development wheel

1. Install from the complete checkout and prepare the [three demos](DEMO.md). Record the wheel digest. Development builds retain the baseline version, so the version string alone cannot identify the tested code.
2. Run `srbl start --workspace PROJECT --package NAME --non-interactive --json`. Supply `--goals FILE` for each attributed goal document. Compare a repeat with `--previous RUN/plan.json`. Inspect the draft paths, unresolved host calls and effects. The command returns a draft with exit 3. The [agent guide](../agent/README.md) covers optional suggestions. An agent cannot authorize a proposition.
3. For an independent project use [the existing project workflow](../../cli/README.md#bring-your-own-contract) to extract, bind and prove the selected properties. Read the resulting Lean statements. A generated name or endpoint mapping alone cannot establish that the intended result is constrained.
4. For the supported fee example, repeat the [source or restricted export check](../tutorials/offline-bundle.md). Review the [evidence levels](CONTRACT.md) and [approval procedure](REVIEW.md). The technical flag permits an unsigned result. Release policy requires independent approval.
5. For external projects, run the [property panel](../../benchmarks/recheck/README.md). The [Increment certificate](../../experiments/wasm/increment/README.md) is a separate direct artifact check on one optimized module.

No hosted run, publication, deployment correspondence or production acceptance follows from these local results. The [manual workflow](../../.github/workflows/qualify.yml) covers repeat installation and consumer checks on Linux and macOS. The full source and compiled fee steps currently target Linux x86_64.
