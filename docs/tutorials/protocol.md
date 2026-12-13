# Inspect protocol inferences

After an offline `srbl repo` run, inspect the current session's advisory
records. The runner automatically checks compatible accounting models.
Use the same session directory you passed to `--out`.

```bash
srbl report "$work" --json | jq '.repository.inferences[] |
  {entrypoints, kind, citation, predicate, assumptions, dependencies,
   intent, proof, correspondence}'
```

The inferred records stay separate from the requirements that control the
exit code. The source and ABI digests bind each suggestion to its inputs.
For example, `owner.require_auth()` followed by a persistent write keyed by
`owner` yields an authorization suggestion. Its `same_key_writes` field
describes textual order. A conditional call may execute on only one branch,
so the record leaves dominance unresolved.

| Kind | Evidence recorded | Remaining question |
|---|---|---|
| Authorization | Principal and invocation scope, explicit arguments or a delegated authorization tree | Does the resolved SDK call run on every relevant path with the intended authorization? |
| TTL | Storage class, key, threshold and requested extension, or a temporary read after expiry | Which entries are live, restored or subject to a host limit? |
| Cross-contract | Peer, symbol, arguments, failure propagation and possible matching methods with ABI and source digests when available | What contract is registered, what does it do, and how does nested rollback affect both stores? |
| Accounting | A candidate transfer check or a storage invariant for supported linear slot relationships and address balances | Do the extracted operations match the model and do all required proof and replay checks succeed? |

For instance storage, an extension concerns instance and code lifetime
independently of individual keys. Dynamic invocation symbols remain unresolved.
A matching method name cannot establish a peer's identity. Authorization,
TTL and cross-contract records stay open even when a related accounting
model passes. See [accounting inference](accounting_inference.md) and
[transfer checks](../../tests/transfer/README.md) for
the assumptions of the extracted transfer model.

The parser recognizes selected direct Rust expressions and simple local
bindings in unambiguous public methods. It skips nested function bodies
and macro arguments, and does not resolve traits, feature flags, generated
code or every alias. An empty advisory list supplies no evidence of absence.
