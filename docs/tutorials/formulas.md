# Check an owner-selected u32 formula

This example uses one pure two-input method in a disposable copy of the
synthetic quota project. The method returns demand plus the lesser of demand
and limit. Supply the expression and optionally one observation to check.

Run from the root of a [primed checkout](quickstart.md) with the installed
wheel active and `jq` available.

```bash
export SRBL_BIN="$(command -v srbl)"
work=$(mktemp -d)
bash scripts/compat/formula.sh "$work/consumer"
cd "$work/consumer"
jq '.claims[0] | {audit,evidence,review}' nested-result.json
jq '.claims[0].counterexample' trace-rule-result.json
```

The [runner](../../scripts/compat/formula.sh) stages the local source and tests,
prepares the SDK audit shim, extracts the method and generates a candidate
statement lock in the disposable directory. Its first rule is equivalent to
the following command, with the original empty scaffold still in place.

```bash
status=0
srbl scalar --inventory extracted/rust-inventory.json --endpoint allowed \
  --operation expr --formula 'add(min(x,y),x)' --observation trace.json \
  --source policy.md --out another-draft --json || status=$?
test "$status" -eq 3
```

`x` and `y` mean the first and second u32 arguments in ABI order. Use
`--operation add`, `sub`, `mul`, `min` or `max` for one operation on that pair.
With `--operation expr`, combine up to 15 calls in 256 characters. Operands
can also be canonical unsigned decimal literals from 0 to 4294967295.

| Expression | Result |
| --- | --- |
| `add(x,1)` | Increment x when x is below the u32 maximum |
| `iflt(x,7,x,7)` | Use x when x is below 7, otherwise use 7 |
| `ifle(x,y,sub(y,x),sub(x,y))` | Absolute difference, including either argument order |
| `ifeq(x,0,0,sub(x,1))` | Decrement x with a floor at zero |

Both comparison arguments must be in range. The last two arguments are
the true and false branches. Only the selected branch needs to satisfy its
bounds. For example, `ifle(x,y,mul(2,x),add(y,x))` requires that twice x
fits when x is at most y, and that y plus x fits when x exceeds y.
Every evaluated addition and multiplication must fit in u32. Subtraction
requires that the right operand is no larger than the left. Minimum and
maximum evaluate both operands. All applicable bounds appear as hypotheses.
No property is claimed outside them.

A draft needs a concrete input pair satisfying all bounds. The planner tries
eight small pairs, the formula literals and the u32 maximum paired with
zero or themselves, then the supplied observation. If none works, supply
an in-domain observation. For conditional or literal formulas with bounds,
the generated signature file includes a Lean proof that the domain is
inhabited. A separate generated example checks the predicted result for
the witness against the extracted method.

The optional observation is a JSON object such as
`{"inputs":[3,7],"observed":6}`. All three numbers must fit in u32. The
planner rejects out-of-domain observations. It records the selected formula
and observation in the goal ID so a different trace needs a new draft.
The statement lock covers the universal rule. A row that disagrees with
the formula can only support a checked negation, even if a custom proof
omits the generated example.
Only the supplied row is used on this path. The original min/max and scaled
fee workflows retain their built-in controls when used without this option.

Without an observation, an unfinished expression proof triggers a bounded
search on eight small input pairs. Lean simplifies the extracted definition
and logs candidate results in `probes.log`. The checker skips out-of-domain
pairs and tries to prove the first disagreement independently. Reduction
can be incomplete or suggest an intermediate value. Only a separate audited
proof of the negation earns a refutation.

## Interpret the six results

| Report | Result | Reason |
| --- | --- | --- |
| `nested-result.json` | Technical proof | Lean proves the nested formula for the entire stated domain. |
| `conditional-result.json` | Technical proof | Lean proves the equivalent conditional rule using twice x on the first branch and y plus x on the second. |
| `trace-rule-result.json` | Checked negation | For the separate addition rule, the supplied pair 3 and 7 returns 6 while the rule requires 10. |
| `automatic-result.json` | Checked negation | Without a supplied observation the search finds that 0 and 1 return 0 while the addition rule requires 1. |
| `agreement-rule-result.json` | Open | On 7 and 3 both calculations give 10. Agreement on that pair cannot establish a universal rule. |
| `unconfirmed-rule-result.json` | Open | The supplied output 5 for 3 and 7 cannot be established against the extracted method. |

Inspect `trace-rule-report/Counterexample.lean` for the checked negation.
It applies the exact selected proposition to the supplied inputs, checks its
domain and proves the observation against the imported root. A failed
positive proof alone leaves the claim open. The tactic template is
incomplete and can leave true rules open.

## Repeat the successful check automatically

From the same consumer directory, run two fresh checks and compare their
receipts. This step requires no signed review.

```bash
srbl qualify --manifest nested-manifest.json --goals nested/goals.json \
  --out nested-qualified --json >nested-qualified.json
jq -e '.status == "qualified" and (.runs | length) == 2' nested-qualified.json
```

The evidence covers an extracted method with the modeled environment and
recorded assumptions. The Wasm regression samples calls. Qualification
does not establish compiler correspondence or full Wasm semantics.
