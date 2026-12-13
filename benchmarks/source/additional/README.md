# Ticket pricing and allocation

The [six cases](manifest.json) use a separate locked Soroban SDK fixture.
The Rust methods use only their numeric inputs. The two tools receive the
same source and prose. The srbl input also includes explicit formulas or
typed Lean propositions, so this suite measures proof and refutation on
specified tasks. It does not measure automatic requirement inference.

| Method | Required domain and result | Expected |
|---|---|---|
| `change_due` | On all u32 pairs, return zero for underpayment and the excess otherwise | Proven |
| `booking_total` | Return seats × fare + 25 when that mathematical result fits in u32 | Proven |
| `gross_limit` | Return the minimum of two u64 quantities | Proven |
| `receivable` | Clamp a signed i64 balance to a minimum of zero | Proven |
| `reserve_amount` | Return the minimum of two u128 quantities | Proven |
| `allocate` | Return the larger of the request and capacity | Refuted |

The last claim is deliberately false. A request for two seats with one
available returns one. Lean must establish the negation and replay it.
A failed proof attempt, timeout or unsupported case does not count.

From the repository root with the [primed toolchain](../../../docs/tutorials/quickstart.md),
run the [multi-suite benchmark](../README.md) or just this fixture.

```bash
export SRBL_HOME="$PWD"
suite=benchmarks/source/additional
out=$(mktemp -d)/tickets
python3 "$suite/test_tickets.py"
python3 "$suite/prepare.py" "$out"
code=0
srbl verify --auto --workspace "$out/contract" --spec "$out/spec.json" \
  --jobs 4 --require-coverage --out "$out/run" --json > "$out/result.json" || code=$?
test "$code" = 1
python3 benchmarks/source/score.py --corpus "$out/manifest.json" \
  --srbl "$out/run/source.json" --out "$out/score.json"
jq -e '.summary.srbl.expected_matches == 6 and
       .summary.srbl.outcomes == {"Proven":5, "Refuted":1}' "$out/score.json"
```

The expected refutation gives this verification run exit code 1. Inspect
each replay and the score instead of expecting a success receipt. To
check the second input with a trusted local Lusterna parser and cached
Cargo dependencies, use the same output directory.

```bash
cp benchmarks/source/corpus/check-spec.sh "$out/"
bash "$out/check-spec.sh" ../lusterna
```

A parser check does not supply Lusterna proof evidence.
