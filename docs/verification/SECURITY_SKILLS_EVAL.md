# Security skills: with and without comparison

Public synthetic cases only (`cli/evals/cases`, five twin pairs). All four
arms ran on commit `547500b`, with the same packet rendering. They are intent
arms with `--max-requests 20` per case, plus `--provider-max-usd 2` for
Claude. Codex runs `gpt-5.6-sol` with `daybreak=true`, the srbl pin, at high
reasoning. Each arm ran with `--provider-skills auto` and again with
`--provider-skills off`. The target row is `abi:PACKAGE::ENDPOINT`. A goal is
met (✓) when the defective twin's endpoint is `flagged_hypothesis` and the
fixed twin's is not. There was one run per arm, so the numbers are
indicative, not statistically significant.

| Case | claude + skills | claude, no skills | codex + skills | codex, no skills |
| --- | --- | --- | --- | --- |
| rounding-redeem-ceil (bug) | flagged ✓ | flagged ✓ | flagged ✓ | flagged ✓ |
| rounding-redeem-floor (fixed) | flagged | flagged | flagged | advisory ✓ |
| auth-missing-spender (bug) | flagged ✓ | none | flagged ✓ | flagged ✓ |
| auth-spender-required (fixed) | flagged | flagged | flagged | advisory ✓ |
| owner-missing-fee-check (bug) | flagged ✓ | advisory | flagged ✓ | advisory |
| owner-checked-fee (fixed) | advisory ✓ | advisory ✓ | advisory ✓ | advisory ✓ |
| received-nominal-credit (bug) | flagged ✓ | advisory | flagged ✓ | advisory |
| received-measured-credit (fixed) | advisory ✓ | flagged | advisory ✓ | flagged |
| approval-residual (bug) | flagged ✓ | none | flagged ✓ | flagged ✓ |
| approval-revoked (fixed) | flagged | flagged | flagged | advisory ✓ |
| **defects flagged** | **5/5** | 1/5 | **5/5** | 3/5 |
| **fixed twins clean** | 2/5 | 1/5 | 2/5 | 4/5 |
| requests | 35, $3.59 | 38, $1.03 | 32, 1.14M tokens | 38, 1.12M tokens |

"none" is `predicate_missing`: the provider's drafts failed validation. No
provider refused.

## Findings

- With skills, both providers catch every planted defect. Without them,
  Claude catches 1 of 5 and Codex 3 of 5. The skills add the missing
  administrator check and the nominal credit for both providers. For Claude
  they also add the missing spender authorization and the residual approval.
  With skills, neither provider flags the measured-credit twin.
- Claude's usage estimate is 3.5 times higher with skills: the prompts carry
  core plus up to seven class skills. Codex token use is about the same.
- Most remaining fixed-twin flags are real side issues in the fixtures, not
  noise:
  - `redeem` updates the accounting but never transfers the assets it
    reports.
  - Every `initialize` stores administrator, token and strategy addresses
    without authorization, so a deployment can be front-run.
  - Removing these side issues from the fixtures would make the fixed-twin
    column measure false positives cleanly.
- Packet rendering mattered. Space-joined tokens turned `assert!(amount > 0)`
  into `assert ! ( amount > 0 )`, which models read as a negated assertion.
  They then flagged negative amounts that the assertion rejects. Discovery
  packets now keep the bang on the macro name (`discovery_context.render`).
- Provider model mattered. srbl runs Codex with `--ignore-user-config`, so
  an earlier run fell back to `gpt-6.3-astra`. That model refused every
  skill-loaded request, citing vulnerability discovery in a financial
  contract. srbl now pins `gpt-5.6-sol` with `daybreak=true`, records the
  pin in the journal and receipts, and lets `--provider-model` and
  `--provider-config` override it. Skills default to `auto` for every
  provider.

## Reproduce

```bash
python3 cli/evals/run_evals.py --arm claude-intent --arm codex-intent --codex-config model_reasoning_effort=high \
  --case rounding-redeem-ceil --case rounding-redeem-floor ... \
  --provider-max-usd 2 --max-requests 20 --provider-skills auto --out "$(mktemp -d)/skills"
# then the same with --provider-skills off
```

Receipts record each request's loaded skills (`provider.events[].skills`)
and the library digest (`provider.skills.library_sha256`).
