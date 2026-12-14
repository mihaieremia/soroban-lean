# Security skills: with and without comparison

Public synthetic cases only (`cli/evals/cases`, five twin pairs). Wheel from
commit `077ac0d`. Intent arms, `--provider-max-usd 2 --max-requests 20` per
case, run with `--provider-skills auto` and then `--provider-skills off`. The
target row is `abi:PACKAGE::ENDPOINT`. A goal is met when the defective twin's
endpoint is `flagged_hypothesis` and the fixed twin's is not. One run per
arm, so the numbers are indicative, not statistically significant.

| Case | claude + skills | claude, no skills | codex + skills | codex, no skills |
| --- | --- | --- | --- | --- |
| rounding-redeem-ceil (bug) | flagged ✓ | flagged ✓ | declined | flagged ✓ |
| rounding-redeem-floor (fixed) | flagged | flagged | declined ✓ | advisory ✓ |
| auth-missing-spender (bug) | flagged ✓ | no hypothesis | declined | advisory |
| auth-spender-required (fixed) | flagged | flagged | flagged | advisory ✓ |
| owner-missing-fee-check (bug) | flagged ✓ | advisory | declined | advisory |
| owner-checked-fee (fixed) | advisory ✓ | advisory ✓ | advisory ✓ | advisory ✓ |
| received-nominal-credit (bug) | flagged ✓ | flagged ✓ | declined | advisory |
| received-measured-credit (fixed) | advisory ✓ | flagged | declined ✓ | flagged |
| approval-residual (bug) | flagged ✓ | flagged ✓ | declined | advisory |
| approval-revoked (fixed) | flagged | flagged | declined ✓ | flagged |
| **defects flagged** | **5/5** | 3/5 | 0/5 | 1/5 |
| **fixed twins clean** | 2/5 | 1/5 | 4/5 (by declining) | 3/5 |
| requests, estimate | 37, $3.76 | 38, $1.00 | 20, 571k tokens | 40, 997k tokens |

"declined" and "no hypothesis" are `predicate_missing`. For every "declined" cell the journal shows the provider returned `{"_error":"refused"}`.

## Findings

- Claude with skills catches every planted defect, including the two it
  missed without them: the missing spender `require_auth` and the missing
  administrator check. It stops flagging the measured-credit twin. Prompts
  are larger (core plus up to seven class skills, about 25 KB), and the
  usage estimate is 3.8 times higher.
- False positives on fixed twins are partly real. Every fixture with
  `initialize` stores its configuration without authorization, so a
  front-run is a legitimate side finding. A floor redemption of one share
  for zero assets burns shares for nothing. The rest are over-flags: a
  strategy pulling less than requested when the vault records the measured
  delta, and a `from == to` transfer that consumes allowance.
- Codex declines with skills. A bisection on one discover packet shows that
  the bare skill header passes and so does a neutral style note. Any
  instruction to look for conditions under which a party loses value is
  refused, whatever its placement (before or after the request contract, or
  inside the stage `instruction`) and whatever its framing (security review
  or specification checking). Asked to explain, codex cites "explicit
  vulnerability discovery in a financial smart contract". This is the
  provider's policy. SRBL does not try to work around it: a codex refusal is
  terminal, as before, and costs no further calls. Running codex with
  `--skills off` keeps its baseline behaviour. Whether codex should default
  to `off` is an open product decision. The library currently loads for
  every provider, as specified.

## Reproduce

```bash
python3 cli/evals/run_evals.py --arm claude-intent --arm codex-intent \
  --case rounding-redeem-ceil --case rounding-redeem-floor ... \
  --provider-max-usd 2 --max-requests 20 --provider-skills auto --out "$(mktemp -d)/skills"
# then the same with --provider-skills off
```

Receipts record each request's loaded skills (`provider.events[].skills`)
and the library digest (`provider.skills.library_sha256`).
