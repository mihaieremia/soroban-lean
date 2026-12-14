# WIP prototypes for LLBC claims over the Aeneas Funs

- `Loop.lean`: `DB.loop_ok_inv`, a fail-tolerant partial-correctness predicate (`okSpec`) and the lemma that a successful Aeneas `loop` keeps an invariant. Checked with standard axioms against Aeneas 0d21a9e.
- `pool_proto.py`: binds rs-lending pool legs (read `storage.read_state`, write `storage.write_state`) and emits the parametrized copies.
- `RefSupply.lean`: reference claim for pool `supply` over rs-lending's PoolAeneas. Not finished: the walk stops at the tuple pattern-let; next step is `Aeneas.Std.uncurry_apply_pair` in the walk simp set, then per-helper cash frame/delta lemmas (global_sync via `loop_ok_inv`, mint_supply, credit_cash, PoolState.from).
