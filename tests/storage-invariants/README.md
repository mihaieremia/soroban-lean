# Accounting invariant

[shares.json](shares.json) describes the [synthetic accounting contract](../workflow/accounting.rs).
The scalar and map value types must match and may be u32, u64 or u128.
The initializer writes a typed zero and an empty map. A credit adds the
amount to both the total and one balance. A debit subtracts the same amount.
Transfer debits and then credits, including when both accounts are equal.
The checker compares the order, operands, storage fields and types in the
extracted method effects with these templates. Unknown methods and unsupported
shapes block the check.

Lean models a finite map as a list of distinct address and quantity pairs.
A missing address has zero balance. The generated theorems prove initialization,
preservation by every named transition and the invariant for all finite
sequences of calls. They also establish uniqueness of keys and the upper bound
on the total. Rollback leaves the committed state unchanged by definition.
The assumptions include checked arithmetic, atomic rollback, stable address
equality, uninterrupted storage lifetime and absence of external mutations.
The proof applies to the explicit transition model. Rust and host correspondence
remain open.

From a primed checkout, exercise the compiler, Lean audit and fresh replay with

```bash
PYTHONPATH=cli python3 cli/test_storage_invariants.py
```
