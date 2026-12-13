# Prove a custom accounting invariant

[The individual bound fixture](individual-bound.json) is a complete trusted
specification for [the accounting contract](../workflow/accounting.rs). It
proves that each account's balance is at most the total shares, for every
address and every reachable state.

Use a primed checkout and the installed CLI. Set `workspace` to a Cargo
project containing the accounting fixture. Use a fresh output directory.

```bash
export SRBL_HOME="$PWD"
work=$(mktemp -d)
srbl storage-invariant --workspace "$workspace" \
  --spec tests/storage-invariants/individual-bound.json \
  --out "$work/result" --json
jq '.expected_types' "$work/result/proof/report.json"
```

To test the generated proof, a false claim and a changed theorem independently
of Cargo, run `PYTHONPATH=cli python3 cli/test_custom_storage.py` from the
repository root.

## Specify the predicate

Keep the state, initializers and transition roles of the
[accounting model](README.md). Replace the predicate with a single Lean
expression in `predicate.lean`. The bound variable `s : State` exposes
fields with the prefix `field_`. Integers are natural numbers constrained
by the model's width bound. Addresses are abstract natural numbers.

```lean
∀ owner : Address, balance s.field_balances owner ≤ s.field_totalShares
```

Set `proofs` to a JSON object with one Lean tactic block per named initializer
and transition. Omit the opening `by`. The generated target is the predicate
applied to `after`. The available hypotheses include

- `validAfter : Valid after` for every endpoint, obtained from the checked
  built-in accounting proof
- `s`, `h : Valid s` and `ih` proving the custom predicate on the previous
  state for transitions
- `a` and `amount` for credit and debit, plus `b` for transfer

For the individual bound, each phase can use the same proof.

```lean
intro owner
have splitSum := separate after.field_balances owner
rw [validAfter.1]
omega
```

The generated induction theorem covers all finite sequences and identity
rollback. The verifier elaborates the target propositions separately in
`Signatures.lean` without any supplied tactics. It compares all custom
theorem type hashes, including the predicate expression, checks local
theorem ownership and audits all declarations for standard axioms.
The command accepts trusted Lean only. Lean code runs locally with the
user's permissions. The checker cannot decide whether a predicate captures
business intent or whether a model matches the production host.
