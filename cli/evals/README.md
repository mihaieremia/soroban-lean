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
main checkout) and `lake build` must succeed. The custody bridge module
(`aeneas-bridge`, `SorobanLeanAeneas.Custody`) is built in it as well,
because custody claims import it. Cases share it read-only.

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
requirement rows with `provider:NAME` intent. `intent_settlement` checks
them against the extracted effects, as it does user intents, and proves or
refutes them in Lean. A refuted intent fails the run with exit 1.
`arm_goal.ARM` replaces the case goal for that arm.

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
  "spec": "../intents/map-ledger.json",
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
- Only the cases a run selects are validated: by `--case`, by acceptance
  tag, or every non-manual case by default. Another case that fails
  validation, for example one written for a newer runner, is named in a
  single warning line on stderr and skipped.
- `manual: true` keeps a long case, such as a corpus scan, out of default
  runs. It runs only when named with `--case` or tagged for an acceptance run.
- `spec`, which is optional, names an independent specification inside the
  case's suite. The runner copies it beside the workspace, never into it,
  passes `--spec` and records its digest.
- `toolchain.env` may not override harness variables. `toolchain.require`
  maps a tool to a required version prefix, compared with the receipt.
- An obligation selector matches exactly one verdict row by `id`,
  `id_prefix`, `entrypoint` (one of the row's endpoints), `entrypoints`
  (the exact list), `reachability` (`replayed` when native replay reached the
  witness), `unchecked` (true for an open row holding an unreached witness),
  `status`, `group` (`requirement` or `advisory`), `operation` or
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
implementation, so each unaided mutant's draft describes the mutated behavior
and is checked. Those two goals stay unmet by design: they measure what
inference alone catches.

The `map-intent-*` cases repeat the four shapes with the declared intent
[`intents/map-ledger.json`](intents/map-ledger.json), a `srbl-map-intent-v1`
document. In it `credit_to` gains `credit`, `debit_from` loses `debit`, and
no other balance changes. `srbl repo --spec` settles that intent against the
extracted effects. It refutes the stale read and both mutants with witnesses
on the `debit_from` key, each checked in Lean. It proves the fixed twin,
which exits 0. Provider arms are off for these cases. With the
specification supplying the requirement, `repo` skips the drafting stages
that would call a provider.

## Acceptance run

[`acceptance.json`](acceptance.json) (`srbl-acceptance-v1`) lists the
acceptance steps. Each step has a tag, the suites it draws from, a minimum
number of cases and whether it is expected `met` or `unmet` (pending work).
Cases opt in with `"tags": ["acceptance:STEP"]`, so private cases are never
named in the repository.

```bash
python3 cli/evals/run_evals.py --acceptance cli/evals/acceptance.json \
  --out ~/.srbl-private-evals/results/acceptance-$(date +%F)
```

A step may set `arms` (default `["offline"]`) and `repeat` (1 to 3). Every
repetition of a case must give a byte-identical receipt. A step may name the `journal` arm,
which replays an earlier live run's provider journal offline. `procedure`
describes how to run the step, for example a live run followed by journal
replay. A step is met when it has enough tagged cases, and each one passes its
expectations and meets its goal. A step with `"require": "expectations"`
gates on expectations only. A step with `corpora` also needs a fresh
error-free run per corpus (cases tagged `corpus:NAME`). It reports a
per-corpus table of endpoints translated natively, codec-conditional
(conditional codec or boundary translation) or needing an adapter, computed
from that run's receipts, with the receipts as evidence. The run fails only if a step expected `met`
is not met. A step expected `unmet` that becomes met is reported, not
failed. `acceptance.json` and `acceptance.md` list every step, with
production host correspondence as an explicit assumption. Results with
private cases must go outside the repository.

Expectation blocks also accept `translation` bounds on the endpoint
translation counts recorded in each receipt, for example
`{"translated_natively": {"min": 1}}`. Counts use the categories `translated_natively`, `codec_conditional`, `adapter_required` and any other raw status. An obligation with `"count": {"min": N}`
requires at least N matching rows in the given status. `settled` accepts any
checked or refuted status, and the `package` selector matches rows on that
package's endpoints.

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

`self-custody-deposit` is a pool whose `deposit` pulls a token from `from`
into the contract and credits the token's reserve. The payer is not
authorized, so it may be the pool itself. The custody draft is then refuted
with a witness that aliases `from` with the contract's own address
(`@pool`). Native replay binds that party to the registered contract,
registers the token as a Stellar asset and confirms reachability.

## Private cases

Private cases live in `$SRBL_PRIVATE_EVALS/cases/*.json` or
`cases/NAME/case.json`, by default
`~/.srbl-private-evals/cases`. Run them with `--suite private`. The runner
refuses a private case directory or an `--out` inside this repository or its
main checkout, and keeps private `path` sources within the private root. Use a
`git` source pinned to a commit for real repositories. Nothing from a private
run is written into the repository. `/cli/evals/results/` is ignored as an
extra guard.
