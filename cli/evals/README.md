# Eval harness

`run_evals.py` measures whether the installed `srbl` CLI, optionally with a
draft provider, reaches pinned verdicts on contracts without help. Every case
runs in isolation:

- a wheel built from the committed tree (`SOURCE_DATE_EPOCH` = commit time),
  or `--wheel`;
- a new virtual environment per case with only that wheel installed;
- a new temporary directory holding the materialized workspace, the run
  directory and `TMPDIR`;
- a cleared environment: the venv and toolchain directories on `PATH`,
  `HOME` for the Cargo, rustup and elan caches and provider logins,
  `CARGO_NET_OFFLINE=true` and the case's toolchain variables. `PYTHONPATH`
  and `CARGO_TARGET_DIR` are never passed through;
- no earlier run, provider journal, `--previous` evidence or chat context.

The soroban-lean Lean library is primed once per Lean source tree under
`--cache` (default `~/.cache/srbl-evals`). It is extracted from the commit,
seeded from an existing `.lake` (`--seed-lake`, default `SRBL_HOME` or the
main checkout) and `lake build` must succeed. Cases share it read-only.

```bash
python3 cli/evals/run_evals.py --out "$(mktemp -d)/offline"
python3 cli/evals/run_evals.py --arm claude --arm codex \
  --provider-max-usd 2 --max-requests 20 --out "$(mktemp -d)/live"
```

The runner exits 0 when every expectation holds, 1 on a mismatch and 2 on a
setup error.

## Arms

| Arm | srbl flags | Cap |
|---|---|---|
| offline | `--mode offline --provider offline` | no requests |
| claude | `--mode hybrid --provider claude --synthetic-root ROOT` | `--provider-max-usd`, `--max-requests`, `--provider-budget` seconds |
| codex | `--mode hybrid --provider codex --synthetic-root ROOT` | `--max-requests`, `--provider-budget` seconds |
| claude-intent, codex-intent | the provider flags plus `--draft-intent` | as above |

Provider arms also pass `--skills` from `--provider-skills` (default `auto`).

The intent arms also ask the provider for intended storage relations from the
interface alone: endpoint names, argument names and types, ABI docs and
declared storage fields, never method bodies. These become locked
requirement rows with `provider:NAME` intent. They stay open until a
settlement backend checks them. `arm_goal` sets their goal, with the same
merge rules as `arm_expect`.

Codex reports token counts, not a cost estimate. Its receipts record tokens
per request and leave the USD estimate empty. Provider arms tolerate extra
verdict rows. The summary lists them under `provider_delta` as new or
changed verdicts, dispositions and source reviews relative to the offline arm
of the same case. `provider-transcript.json` holds every response.

## Case format (`srbl-eval-case-v1`)

```json
{
  "format": "srbl-eval-case-v1",
  "id": "map-alias-stale-read",
  "description": "What the case exercises",
  "source": {
    "kind": "path", "path": "../fixtures/map-ledger",
    "files": [{"dest": "Cargo.lock", "from_repo": "experiments/wasm/fee.lock",
               "replace": [["fee-split-contract", "map-ledger"]]}],
    "patches": [{"file": "src/lib.rs", "old": "exact text", "new": "replacement"}]
  },
  "toolchain": {"env": {"RUSTUP_TOOLCHAIN": "stable"}, "require": {"rustc": "rustc 1.100."}},
  "command": ["repo", "--jobs", "2"],
  "arms": ["offline", "claude", "codex"],
  "timeout_seconds": 1800,
  "expect": {"exit_code": 3, "status": "incomplete", "exhaustive": true, "obligations": [
    {"select": {"group": "advisory", "operation": "storage_reconciliation"},
     "status": "refuted_under_model",
     "witness": [{"eq": ["arguments.credit_to", "arguments.debit_from"]}],
     "predicate": [{"equals": ["observations.1.sign", -1]}]},
    {"select": {"id": "abi:map-ledger::rebalance"}, "status": "open",
     "reason": {"disposition": "predicate_missing", "diagnostic": "no matching source pattern"}}
  ]},
  "goal": {"obligations": [{"select": {"operation": "storage_reconciliation"}, "status": "refuted_under_model"}]},
  "arm_expect": {"claude": {"exit_code": 3}}
}
```

- `source.kind` is `path` (relative to the case file, inside its suite) or
  `git` with `repo`, a full 40-hex `commit` and an optional `subdir`, which
  is extracted with `git archive`. `files` writes extra files. `from_repo`
  reads one from this repository, such as a shared lockfile. Each patch must
  match exactly once. Symlinks are rejected.
- `command` is the srbl subcommand and flags. The runner appends
  `--workspace`, `--soroban-lean`, `--out`, `--json` and the arm flags.
- `toolchain.env` may not override harness variables. `toolchain.require`
  maps a tool to a required version prefix, compared with the receipt.
- An obligation selector matches exactly one verdict row by `id`,
  `id_prefix`, `entrypoint` (one of the row's endpoints), `entrypoints`
  (the exact list), `status`, `group` (`requirement` or `advisory`), `operation` or
  `disposition`. Rows come from `repository.json` joined with the inference
  records in the JSON result. `exhaustive` rejects unmatched rows in the
  offline arm.
- An expected `refuted` status also accepts `refuted_under_model`, and
  `checked` accepts `checked_under_model` or `proved`. Unknown selector keys
  are rejected.
- `witness` and `predicate` constraints address the counterexample and
  draft predicate with dotted paths: `eq` and `ne` compare two paths and
  `equals` compares a path with a literal.
- `arm_expect.ARM` adjusts `expect` for one arm. Top-level keys replace the
  base. Each obligation replaces the base obligation with the same selector
  or is added. For example, provider arms turn the endpoint's
  `predicate_missing` into an `advisory_hypothesis`, or a
  `flagged_hypothesis` when a provider reports a counter-scenario.
  `reason.disposition` may list the allowed values.
- `expect.sdk` maps a package to its expected SDK disposition (`sdk`,
  `host`, `semantics`, `toolchain`, `target`, `toolchain_applied`), compared
  with `repository.json`. For a non-modeled package, every row touching the
  package must carry the same disposition and its SDK assumption.
- `expect` is the regression gate and fails the run. `goal` states what
  catching the issue means. An unmet goal is reported, and is a skipped
  JUnit test, but does not fail the run. A gap is measured rather than hidden.

## Outputs

| File | Stable across offline reruns |
|---|---|
| `summary.json`, `summary.md`, `junit.xml` | yes |
| `ARM/CASE/receipt.json`: tool versions, wheel and input digests, normalized command and environment, verdict rows, expectation results, provider requests, estimates and tokens | yes |
| `timing.json`, `ARM/CASE/timing.json`: start time and phase durations | no |
| `ARM/CASE/srbl.stdout.json`, `srbl.stderr.log`, `run/`: raw CLI output and evidence | no, contains paths and times |
| `ARM/CASE/provider-transcript.json`: the provider journal with every response | provider arms only |

Absolute paths in receipts become `<work>`, `<soroban-lean>`, `<out>` and
`<home>`. Two offline runs on one commit should give identical receipts and
summaries. Check with
`diff -r -x timing.json -x srbl.stderr.log -x srbl.stdout.json -x run A B`.

## Public cases

`fixtures/map-ledger` is a synthetic contract that moves two balances in one
Address-keyed map. The cases are the stale-read aliasing bug, which reads
both balances before writing either, its fixed twin, a sign flip and a
dropped write. Offline `srbl repo` refutes the stale read with an aliasing
witness in Lean and checks the fixed twin. It infers drafts from the
implementation, so each mutant's draft describes the mutated behavior and is
checked. Both mutant goals stay unmet until an independent intent can be
pinned for map reconciliation.

Five security twin pairs exercise the provider skills, one small fixture
each: `share-vault` (redeem rounds up, against floor), `allowance-ledger`
(`transfer_from` without the spender's `require_auth`), `fee-config`
(`set_fee_bps` without the administrator check), `deposit-pool` (credits the
nominal amount instead of the measured balance delta) and `strategy-vault`
(an approval to the strategy is never revoked). The offline arm pins every
row exhaustively by id, so a change that loses evidence fails the suite.
The goal for a defective twin is a `flagged_hypothesis` on the endpoint; for
the fixed twin it is the absence of a flag, so a false positive is measured.
Compare provider arms with and without skills by running the same arms with
`--provider-skills auto` and `--provider-skills off` into two output
directories. Receipts record the loaded skills per request and the library
digest.

The `sdkNN-map-ledger` cases pin the fixed twin to soroban-sdk 20.5.0,
22.0.7 and 30.0.0 with lockfiles under `fixtures/locks`. They need the
toolchains in the [SDK version table](../../docs/tutorials/sdk-versions.md)
(1.86.0 for 20 and 22, a 1.100 release for 30) in the rustup home.

## Private cases

Private cases live in `$SRBL_PRIVATE_EVALS/cases/*.json` or
`cases/NAME/case.json`, by default
`~/.srbl-private-evals/cases`. Run them with `--suite private`. The runner
refuses a private case directory or an `--out` inside this repository or its
main checkout, and keeps private `path` sources within the private root. Use a
`git` source pinned to a commit for real repositories. Nothing from a private
run is written into the repository. `/cli/evals/results/` is ignored as an
extra guard.
