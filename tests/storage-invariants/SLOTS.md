# Prove a relation between storage slots

The [bounds contract](../workflow/slots.rs) initializes a lower u32 to 10
and an upper u64 to 20. Its two methods decrease the lower bound and
increase the upper bound. The [JSON specification](slots.json) requires
the gap to remain at least 10. Run from a primed checkout with the installed
CLI, Bash, jq and the offline SDK dependencies.

```bash
work=$(mktemp -d)
bash scripts/compat/slots.sh "$work/slots"
jq '{status, bindings, theorem_types, assumptions}' "$work/slots/ordered-result.json"
jq '{status, counterexample}' "$work/slots/stronger-result.json"
```

The example requires both a proof and a separate refutation. Increasing the
required gap to 11 makes the initial state violate it. Lean checks the
negation of the universal claim, including reachability of the witness.
The script also checks both Wasm digests and runs a finite SDK test of
the constructor, updates and rollback on arithmetic failure.

For your own trusted Cargo project, start with a fresh output directory.

```bash
srbl storage-invariant --workspace "$workspace" --spec slots.json --out "$work/check" --json
```

## Input language

Use `srbl-slots-v1` with an id, state, initializers, transitions and one
predicate. Match every exported method exactly once. Initializers must
write every slot without reading existing values. Each method uses one
storage binding, direct enum keys and straight-line operations.
Use 32-, 64- or 128-bit integers. All fields, locals, arguments and numeric
results in a model must share signedness. Field names use the
enum variant with its first letter lowercased. Durability can be persistent,
temporary or instance. Reads assume the slots are present.

| JSON | Interpretation |
|---|---|
| `{"storage":"lower"}` | Read a named field from the modeled state |
| `{"add":[a,b]}` | Mathematical sum of two terms |
| `{"scale":[3,a]}` | Multiply a term by a positive integer constant |
| `{"le":[a,b]}` | Compare terms with le, lt, ge, gt, eq or ne |
| `{"and":[p,q]}` | Combine predicates with and, or or implies |

Here a and b stand for nonnegative integers or nested term objects.
The predicate uses natural numbers for unsigned slots and integers for signed slots. The transitions separately
check machine widths and arithmetic guards. A failed operation leaves the
committed model unchanged.

## Evidence boundary

The checker compares the ABI and dispatcher with the source inventory.
It checks Charon call order, arities, storage receivers, promoted enum
keys and supported literals. It generates typed transitions, proofs for
unchanged slots, one initialization witness at zero-valued arguments,
preservation theorems and induction over all finite reachable sequences.
A second Lean run repeats the checks in a fresh directory.

The generated model assumes atomicity, live entries, checked arithmetic
and no external writes. Operand correspondence, SDK implementations,
serialization, expiry and production execution are separate obligations.
The initializer witness requirement can leave a valid model open if its
only successful initializations require nonzero arguments. Transition
success is conditional. A preservation proof does not imply a method
always succeeds.

A checked model returns 0. A replayed refutation under the model returns 1.
A blocked extraction or proof returns 3 and cannot earn a receipt. A failed
proof alone never establishes a refutation.

## Assert returned values

The [return fixture](../workflow/slot_returns.rs) returns the old and new
lower bounds as a tuple and the new upper bound as a scalar. The optional
`returns` section of [returns.json](returns.json) fixes the expected values
in ABI order, including a one-element list for a scalar.

```json
{
  "returns": {
    "decrease": [{"pre": "lower"}, {"post": "lower"}],
    "increase": [{"post": "upper"}]
  }
}
```

A selector may also name a typed argument, for example `{"argument":"amount"}`.
The compiler checks widths, arity and selector names. Each `return_*` theorem
uses the independently specified observations on a successful invocation.
The `invoke_*_result` theorem describes the modeled return expression and its
bounds. The projection theorem relates that same invocation to the storage
transition used by induction. A failed operation has no successful result.

Flat tuples of two to twelve integer components and scalar integers are
supported. The model requires a supported straight-line body. Unsupported
helpers or SDK calls still require a separate interpretation. Source binding
checks the ABI and supported effects. Return operand equivalence with the
compiler output remains an assumption.

Run `PYTHONPATH=cli python3 cli/test_slot_returns.py` from the root to check
the examples, including a reversed tuple that must fail its fixed assertion.
