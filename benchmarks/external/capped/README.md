# OpenZeppelin Capped

The [panel](../../panel.lock.json) selects one rule for the [library example](https://github.com/OpenZeppelin/stellar-contracts/blob/a6e004220a5fa5319ab400aa509d24229fa3ba4a/examples/fungible-capped/src/contract.rs). Given an initialized nonnegative cap and a supply in range, a successful mint preserves the cap and records exactly the old supply plus the amount. An absent supply reads as zero. [CappedProof.feasible](Proof.lean) also proves success for any nonnegative amount up to the remaining capacity under the successful host and balance assumptions below. This includes the boundary. Independent review remains pending.

## Reproduce

Use the installed wheel and the [registry prerequisites](../../registry/README.md). Prime the Cargo cache for SDK 28 testutils, the fee example's Lake packages and the pinned extractor under `AENEAS_HOME`. Point the panel argument at the registry output that contains `oz-capped/source.tar`. From the Soroban Lean checkout with the installed wheel's environment active, run

```bash
export SRBL_BIN="$(command -v srbl)"
python3 benchmarks/external/capped/run.py --panel .srbl/panel/frozen \
  --out "$(mktemp -d)/capped"
```

The [runner](run.py) unpacks the verified archive into a fresh directory and keeps Cargo offline. It invokes the installed CLI's doctor and scan, then builds the panel's optimized release independently. The [observer](observe.rs) runs as a new integration test in this copy only. It imports the exact optimized bytes, constructs two instances, checks successful mints below and at the cap, and checks rejection of one extra unit. It observes cap, balance and supply with caps 1000 and i128::MAX. This is finite Wasm evidence. The scan's unoptimized inventory artifact is separate.

## Adapted extraction

1. The native scan resolves `Compose<(Capped,)>` to `Capped.mint` at the example's method on line 28. The [bridge](bridge.py) runs the installed wheel's extractor commands from the real mint dispatcher with the capped and total supply storage modules included.
2. The pinned Aeneas version reports a bottom value at both checked additions when the SDK panic branches are treated as ordinary calls. The bridge preserves `original.llbc` and lowers exactly four calls to `Env::panic_with_error` returning Rust `!` into LLBC Panic terminators, retaining the callee name and unwind path. These are the overflow and cap checks in `check_cap`, and the negative amount and overflow checks in `increase_total_supply`. This transformation is trusted. Error codes are outside the claim.
3. The runner compares the regenerated root to the native scan and checks a digest of six generated Lean declarations. They cover the public method, `Capped.mint`, `check_cap`, `total_supply`, the total supply extension's `mint` and `increase_total_supply`. The two [binding environments](Bindings.lean.in) use the same verbatim declarations for a pure result and a stateful storage interpretation. [CappedProof.mint](Proof.lean) checks both, including the state after the supply write. Removing that write must prevent the proof from compiling.
4. The output preserves both LLBC files, generated Lean, proof and audit logs, the wrong-write control, Wasm test log, pinned type digests and `summary.json`. This case uses a project-specific proof harness. The general CLI policy checker does not issue this result.

The [assumptions](subject.json) include correct extraction, successful storage conversions, a live initialized instance cap supplied by `query_cap`, and a successful `Base.mint` continuation that preserves the supply and cap keys. The latter covers only the projection relevant to this rule. The model omits balances, events, TTL changes, resource use and abort rollback. The constructor and every possible writer are outside the proof. There is no authorization, token-wide invariant, production deployment or whole-Wasm correctness claim.
