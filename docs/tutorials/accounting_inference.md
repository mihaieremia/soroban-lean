# Infer accounting relationships

Use the [primed checkout](quickstart.md) and an installed CLI. This example
runs a synthetic two-slot contract with no supplied design or specification.

```bash
export SRBL_HOME="$PWD" CARGO_NET_OFFLINE=true
work=$(mktemp -d)
mkdir -p "$work/contract/src"
sed 's/fee-split-contract/slot-bounds/g' examples/fee-split/contract/Cargo.toml > "$work/contract/Cargo.toml"
sed 's/fee-split-contract/slot-bounds/g' experiments/wasm/fee.lock > "$work/contract/Cargo.lock"
cp tests/workflow/slots.rs "$work/contract/src/lib.rs"
rc=0
srbl repo --workspace "$work/contract" --out "$work/run" --json > "$work/result.json" || rc=$?
test "$rc" = 3
jq '.repository.inferences[] | select(.kind=="accounting") |
    {citation,predicate,assumptions,intent,status,replay,correspondence}' "$work/result.json"
```

Exit 3 is expected here because the source requirements remain open.
The advisory model check can succeed independently. Every inference stays advisory. The source citation,
ABI digest and effect digest bind the observation to the inventory. In this
example the lower bound starts at 10 and can only decrease. The upper bound
starts at 20 and can only increase. The generated claim is
`lower + 10 ≤ upper` on all reachable model states. The checks include
initialization, preservation, enabled initialization and induction.

## Supported shapes

- For two to sixteen initialized unsigned slots, track each update by its
  argument and sign. Try an aggregate equal to two components, a conserved
  sum, then a constant or monotone difference. Return the first supported
  relationship. Distinct arguments cannot cancel merely because the same
  arithmetic operator appears. Require literal initializers, typed unwrapped
  reads and straight-line updates. Unsupported operations skip this inference.
- For a persistent total and an address map with the same unsigned width,
  recognize initialization, credit, debit and transfer by ordered reads,
  operands and writes. The generated invariant equates the stored total to
  the sum of all balances. See [the fixture](../../tests/workflow/accounting.rs).
- For the [two-account transfer](../../tests/transfer/README.md), require
  the supported ABI and method body. The separate transfer checker uses the
  extracted method with stateful SDK semantics. It checks conservation of
  the pair, framing of other accounts and rollback under the modeled outcomes.

The first two checks require selection of the entire package ABI. The
transfer check applies to a single selected endpoint. The inferred
`stateful` object records the exact input to the model checker. Preserve
`intent = inferred` even after a successful replay. The model assumes live,
faithfully encoded state and atomic failure. The generated induction proof
does not establish Rust, deployed Wasm or production host equivalence.

Run the portable controls and the local Lean induction cases from the root.

```bash
python3 cli/test_protocol_accounting.py
```
