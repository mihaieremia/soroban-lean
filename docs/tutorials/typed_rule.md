# Verify a typed JSON rule

Start with a [primed checkout](quickstart.md) and its matching installed
wheel. This example checks the minimum returned by the synthetic market
contract. The input names come from the scanned ABI. Run from the repository
root with a fresh working directory.

```bash
export SRBL_HOME="$PWD"
work=$(mktemp -d)
python3 benchmarks/source/corpus/prepare.py "$work/market"
cat > "$work/min.json" <<'JSON'
{
  "format": "srbl-spec-v1",
  "entrypoints": ["matched-contract::cap_order"],
  "properties": [
    {
      "id": "typed-min",
      "description": "Return the smaller argument",
      "locked": true,
      "typed": {
        "ensures": [
          {"eq": [
            {"result": true},
            {"min": [{"arg": "requested"}, {"arg": "available"}]}
          ]}
        ]
      }
    }
  ]
}
JSON
srbl verify --auto --workspace "$work/market/contract" --spec "$work/min.json" \
  --jobs 1 --out "$work/proofs" --json > "$work/report.json"
jq '.packages["matched-contract"].endpoints.cap_order |
    {status, replay, findings, statement_sha256}' "$work/report.json"
```

The expected endpoint status is `proved_under_assumptions` with replay
`passed`. The selection covers one method. Each selected endpoint must
type-check the same rule against its own ABI. The compiler builds a Lean
proposition and uses the ordinary source verification and replay path.
Translation support, proof automation and model assumptions still determine
which properties can be checked.

## Write a rule

A `typed` object accepts an optional `requires` array of predicates and
exactly one outcome. Every precondition must hold. An `ensures` array
requires success and every listed predicate. A `fails` string requires
the specified Aeneas failure. To check disjoint success and failure domains,
define two rules with their respective preconditions. For example, the
following object asserts an integer overflow when adding two u32 values
whose mathematical sum exceeds the largest u32.

```json
{
  "requires": [{"gt": [{"add": [{"arg": "x"}, {"arg": "y"}]}, 4294967295]}],
  "fails": "integerOverflow"
}
```

Supported failures are `panic`, `integerOverflow`, `divisionByZero`,
`assertionFailure`, `arrayOutOfBounds` and `maximumSizeExceeded`. These
describe the translated computation. Host errors and rollback require
separate stateful evidence.

| Expression | Meaning |
|---|---|
| `{"arg":"x"}`, `{"old":"x"}` | Explicit input named x |
| `{"result":true}` | Single return value |
| `{"new":0}`, `{"new":1}` | Zero-based return component. Only index 0 is valid for a single value. |
| `{"sub":[a,b]}` | Mathematical difference. Other binary forms are add, mul, min, max, div and mod. |
| `{"le":[a,b]}` | Numeric order. Other comparisons are lt, gt, ge, eq and ne. |
| `{"and":[p,q]}` | Conjunction. Also supports or, binary implies and unary not. |
| `{"len":x}` | Number of elements in a vector, map or byte string |
| `{"at":[v,i]}`, `{"first":v}`, `{"last":v}` | Optional u32 vector lookup. Negative and out-of-bounds indices yield none. |
| `{"is_some":x}` | An optional u32 is present |
| `{"var":"item"}` | Variable in an enclosing forall or exists |
| `{"key":x}`, `{"value":x}` | Projections of a quantified map entry |

Expression operands in the table stand for nested JSON expressions. JSON
integers and booleans are literals. Numeric arithmetic uses Lean integers,
including subtraction on unsigned inputs. Division and remainder use Euclidean semantics. A divisor may be a
positive integer literal. In a postcondition it may also be an ABI argument
whose positivity follows from simple conjunctive preconditions. For example,
`{"ne": [{"arg": "b"}, 0]}` is enough for unsigned `b`. Signed inputs need
a positive lower bound. Disjunctions and implications do not establish that
bound for other expressions. Specify the intended success domain explicitly
if the Rust operation may overflow. For signed Rust arithmetic, check the
rounding direction when the dividend may be negative.

Supported ABI types include signed and unsigned 32, 64 and 128 bit integers,
bool, Option of u32, Vec of u32, Bytes and Map from u32 to u32. A single
output or a pair is supported. Collection rules inherit the shim's
assumptions on decoding, handle validity, lengths, resources and map order.

## Observe transitions and collections

A method taking two balances and returning their updated pair can state
conservation using explicit old and new values.

```json
{
  "ensures": [
    {"eq": [
      {"add": [{"new": 0}, {"new": 1}]},
      {"add": [{"old": "left"}, {"old": "right"}]}
    ]}
  ]
}
```

A method returning a vector of event IDs can require that its result
contains a specified ID.

```json
{
  "ensures": [
    {"exists": {
      "in": {"result": true},
      "as": "event",
      "where": {"eq": [{"var": "event"}, {"arg": "id"}]}
    }}
  ]
}
```

Use `forall` with the same fields for universal quantification. It holds
on an empty collection, so include a length condition if nonemptiness is
required. A returned event vector establishes a property of that vector
only. A claim about emitted host events needs a separate trace binding.
Likewise, `old` and `new` observe explicit inputs and outputs. A persistent
ledger relation requires the [storage workflow](storage-auto.md).

The parser accepts up to 512 expression nodes, nesting depth 32 and
integer magnitudes up to 256 bits. It rejects unbound names, shadowed
quantifiers, postconditions with no result dependency, result references in
preconditions and simple contradictory scalar bounds. More complex domains
still require a separate check for satisfiability. Unsupported syntax stays
outside the checked fragment.

Run the portable controls and the live Lean examples with a primed
`aeneas-bridge` build.

```bash
PYTHONPATH=cli python3 cli/test_typed_rule.py -v
```

## Diagnose a rejected draft

A [hybrid run](hybrid.md) can return a structured diagnostic to the draft
author within the attempt and provider budgets. For example, an arithmetic
expression might use a comparison as its second operand.

```json
{"typed":{"ensures":[
  {"eq":[{"result":true},{"add":[{"arg":"x"},{"lt":[{"arg":"x"},5]}]}]}
]}}
```

For a single u32 result and a u32 argument named `x`, the compiler identifies
the offending expression with a JSON pointer relative to the draft envelope.
The rejection in the provider event contains these fields.

```json
{
  "code": "sort",
  "path": "/predicate/typed/ensures/0/eq/1/add/1",
  "expected": "int",
  "found": "prop",
  "hint": "Preserve the complete cited rule, domain and effects. Return null if unsupported.",
  "retryable": true
}
```

A domain mismatch reports the domain derived from the rejected predicate.
That label describes the compiler's interpretation. The original requirement
still determines which inputs must be covered. The author must preserve the
requirement or abstain. A conflict with a known interpretation and a null
predicate both stop redrafting. The independent reviewer sees the compiled
claim without the rejection history. Every revised claim must still pass
the normal verification and replay checks.
