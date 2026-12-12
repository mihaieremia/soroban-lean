# Verification program

[Immutable registry](backlog.json) · [Task ledger](ledger.json) · [Runs](status/)

The ledger inherits its top-level base unless overridden per task. Each evidence record identifies commands, results and hashes. Task acceptance records engineering tests only. A null reviewer means no independent sign-off. Keep release qualification separate.

## A1 · roadmap.kiXD

Initial checkout was clean. Comparing the planning revision with the ledger base showed changes in benchmarks/README.md, benchmarks/translate.py, docs/RELEASE.md, docs/VERIFICATION_PLAN.md and examples/storage-contract/additional/requirements.json. Retain the 193-endpoint series separately from the property panel. Reuse the consumer runner, statement locks and existing v1 stages. The fee, storage, quote and two-counter examples are local. The adjacent lending snapshot has local changes and earns no release credit. Partner intake remains pending.

Use the [matrix](../../cli/compatibility.json) and [Linux setup](../../.github/workflows/srbl.yml). This x86_64 Linux run uses Rust 1.100.1 for the compiled fixture, versus CI 1.100.0. No macOS result. The handoff checks confirmed the three saved cases and both fee digests. The baseline wheel rejected the proposed check command with exit 2 and no JSON. This is the initial failing export-policy test. The fee source proof passed and evidence requires review.
