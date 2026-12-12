# Verification program

[Getting started](../tutorials/quickstart.md) · [Qualification](QUALIFICATION.md) · [Evidence levels](CONTRACT.md) · [Independent review](REVIEW.md)

## Read the evidence

| Question | Record |
| --- | --- |
| What did the roadmap require? | [Frozen task registry](backlog.json) |
| What was implemented and what remains open? | [Implementation ledger](ledger.json) |
| What ran on each wheel? | [Qualification report](QUALIFICATION.md) and [machine-readable results](status/) |
| How can another maintainer repeat a check? | [Offline replay](../tutorials/offline-bundle.md) and [external panel](../../benchmarks/recheck/README.md) |

From the repository root, run `python3 scripts/compat/ledger.py` to check task
dependencies, tracked evidence paths and SHA-256 values. This checks record
consistency. To rerun proofs, follow the linked reproduction instructions.

## Interpret task states

- **Accepted** means the engineering acceptance checks were met.
- **Review** means independent review or reproduction remains outstanding.
- **Blocked** means a dependency or release gate remains open.

The ledger uses its top-level base unless a task specifies another revision.
A null reviewer records no independent sign-off. The same CLI version can
identify several development builds, so compare wheel hashes.

## Baseline

[The initial comparison](status/A1.json) records the planning revision,
checkout state, tool versions and existing consumer projects. The
[translation series](../../benchmarks/README.md) keeps the original
193-endpoint denominator. The [external property panel](../../benchmarks/registry/README.md)
uses three independent requirements. Neither measurement represents deployed
contract coverage.
