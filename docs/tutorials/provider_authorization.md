# Authorize production property generation

The [repository workflow](repository.md) defaults to local verification.
It can use an existing Claude Code Pro or Max subscription for property
discovery, drafting and review on a specifically authorized production
workspace. This requires permission to send those inputs to Claude.
An authorization manifest expresses the operator's selection and pins
the files. It does not establish ownership, grant organizational permission
or authenticate a signer.

## Prepare a local manifest

Use a trusted checkout, a [primed CLI installation](quickstart.md) and
the virtual environment that provides `srbl`. Set `workspace` to the Cargo
workspace root with a pre-existing lockfile. Select contract packages
explicitly when only a subset is authorized. Omitting `--package` selects
every workspace contract with a cdylib target.

```bash
work=$(mktemp -d)
python -I -m srbl_core.provider_authorization --workspace "$workspace" \
  --package vault --package factory --out "$work/scope.json"
cat "$work/scope.json"
```

This step runs local Cargo metadata and hashes files. It makes no provider
request. The manifest must be a new file outside the repository and outside
the eventual evidence directory. It records the absolute workspace,
selected package paths, Cargo manifests and lockfile, selected Rust library
entry files, Rust sources under each selected package's `src/` directory,
the provider, and allowed stages. Symlinks within those source trees are
refused. Helper code outside the selected source set is excluded from
authorization, including path dependencies elsewhere on disk.

To include written requirements, provide the same `--design` or `--spec`
paths when creating the manifest and when invoking the CLI. They are
separately pinned. Inspect the selected files before sending. Rust token
extraction strips comments and replaces string literals, but identifiers,
numbers, logic and requirement text can still contain private information.

## Start the authorized run

```bash
srbl repo --workspace "$workspace" --package vault --package factory \
  --mode hybrid --provider claude --authorization "$work/scope.json" \
  --attempts 2 --max-requests 20 --timeout 120 --budget 600 \
  --out "$work/run" --json > "$work/result.json"
```

Use a new output directory. The explicit `--authorization` flag opts in
for this run. It cannot be combined with `--synthetic-root`. That flag
remains for isolated synthetic fixtures only. There is no implicit provider
fallback. The subscription adapter checks local authentication, refuses
credential overrides and invokes Claude in an isolated temporary directory
with tools disabled.

The production scope permits only these packet types.

| Stage | Permitted content |
|---|---|
| Discovery | Selected target and ABI, source citations, bounded Rust method and reachable helper tokens, context digest, completeness flag and structured retry feedback |
| Proposal | A cited requirement, ABI, target and structured retry feedback |
| Review | Source context or a cited requirement with the proposed claim |

The CLI rechecks the manifest, source set, hashes and packet citations before
each dispatch. Production authorization excludes remote proof engineering,
build repair and raw logs. Local verification and repair remain available.
Each source discovery may need both a proposal and a separate review.
Choose request and time budgets accordingly. Budget exhaustion can leave
requirements open. An accepted hypothesis is advisory until it has a
supported formal predicate and an independent proof. Inferring behavior
from source cannot establish business intent.

## Continue or replay

`srbl continue` can make additional requests under the original configuration.
Changed authorization, package scope or inputs require a new run. Keep
the original evidence directory private because its queue contains response
bodies. The manifest and absolute paths are local metadata.

```bash
srbl replay --evidence "$work/run" --offline --out "$work/replay" --json
```

Offline replay uses saved responses and does not request authorization to
send anything. The original workspace and verification inputs are still
needed. Read the exit code and [report dispositions](repository.md) to
distinguish a reproduced incomplete run from a successful verification.
