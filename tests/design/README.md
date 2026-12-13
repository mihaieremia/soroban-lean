# Verify named arithmetic from Markdown

Run from the tool checkout with the installed CLI and primed caches.
The [synthetic contract](lib.rs) provides three arithmetic methods and a
percentage fee split. Its package name matches the existing rounded fee
fixture so the same lockfile works for both implementations.

```bash
export SRBL_HOME="$PWD" CARGO_NET_OFFLINE=true
work=$(mktemp -d)
mkdir -p "$work/project/src"
cp tests/fixtures/rounded/Cargo.toml "$work/project/"
sed 's/^name = "fee-split-contract"$/name = "percentage-fee"/' \
  examples/fee-split/contract/Cargo.lock > "$work/project/Cargo.lock"
cp tests/design/lib.rs "$work/project/src/"
cat tests/design/arithmetic.md tests/design/fee-ceiling.md > "$work/design.md"
srbl verify --auto --workspace "$work/project" --design "$work/design.md" \
  --jobs 2 --require-coverage --out "$work/ceiling" --json > "$work/ceiling.json"
jq '.coverage, .properties[].description' "$work/ceiling/report.json"
```

The [arithmetic rules](arithmetic.md) require the named u32 arguments to
match the scanned ABI. The sum and product must fit in u32. Subtraction
assumes that the second input is at most the first. These obligations
leave overflow and underflow behavior outside the claim.

The [ceiling rule](fee-ceiling.md) specifies that the second tuple component
is the upward-rounded charge. Both components must sum to the original
amount. The permitted rate domain runs from zero through the stated
denominator, inclusive. For the [floor rule](fee-floor.md), use the existing
rounded fixture instead and verify its single method.

```bash
cp tests/fixtures/rounded/src/lib.rs "$work/project/src/"
srbl verify --auto --workspace "$work/project" --design tests/design/fee-floor.md \
  --require-coverage --out "$work/floor" --json > "$work/floor.json"
```

Each requirement occupies one line. The existing [wrapped fee policy](../fixtures/rounded/policy.md)
is also accepted as a single complete document. Its rate ceiling must match
the denominator. The automatic driver supplies the ABI scan. For separate spec generation with `srbl design`, pass the corresponding
`--scan "$work/floor/scan/report.json"` or `--scan "$work/ceiling/scan/report.json"`.
Missing or mismatched argument names and unsupported qualifications stay open.

## Quantified rules

With a scan, the design compiler also recognizes complete sentences like these.

```text
bill: Whenever count times unit plus 17 fits in u32, succeed and return count times unit plus 17.
delta: For all before and after, succeed and return their absolute difference.
cap: For every u128 limit and total, succeed and return their maximum.
```

The guard and returned expression must agree. The offset is a nonnegative
u32 constant. On this domain the intermediate sum or product fits too.
The compiler checks argument names in ABI order and the result type. It
also supports a subtraction clamped at zero, signed extrema against zero,
and a pair of equal-width scalar inputs for minimum or maximum. Only
recognized whole sentences produce obligations. Unmatched text stays open.
