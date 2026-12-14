# Custody drafts: records that track token custody

Status: implemented. Library side in
`aeneas-bridge/SorobanLeanAeneas/Custody.lean` and `CustodySac.lean`; CLI side in
`storage_effects.py`, `state_candidates.py` and `map_drafts.py`
(`record_tracks_custody`). The CLI rules below describe what is built.

## The invariant

`map_drafts.py` proves or refutes per-key reconciliation of a contract's own
map: `post[k] = pre[k] + Σ changes`. That says nothing about whether the map
matches the tokens the contract actually holds. Pools of the AMM or lending
kind keep a record such as `reserves: Map<Address, i128>` keyed by token, and
they move tokens with token-client calls. The stronger property is:

> **Record tracks custody.** For each token `t`, the change of the record at
> `t` equals the change of the pool's balance of `t` at the token contract.

In Lean (`Custody.TracksCustody`):

```lean
rec s' t - rec s t = bal s' t pool - bal s t pool
```

For a straight-line flow, the custody change is `custodyDelta moves t pool`.
This is the signed sum of the amounts of the moves whose token is `t`: `+amt`
when the pool receives, `-amt` when it sends, and zero for a self-move
(`Trace.balance`). The draft therefore reduces to a statement about the
record's own delta (`tracksCustody_iff_of_trace`):

```lean
rec s' t - rec s t = custodyDelta (Step.moves steps) t pool
```

Two invariants follow by induction over transactions:

* `reconciled_preserved`: `record = custody`;
* `covered_preserved`: `record ≤ custody`. This one survives direct
  donations to the pool, which move custody without touching the record.

## (a) Recognising custody observations in extracted effects

Add one effect kind to the effect records, `TokenCall(token, op, args, bind)`,
produced when a method call's receiver is a token client.

| Rust | Move or frame | Lean bridge lemma |
|---|---|---|
| `token::Client::new(&e, &t).transfer(&from, &to, &amt)` | move `⟨t, from, to, amt⟩` | `CustodySac.sacTransferOn_moveEffect`, `ozTransfer_moveEffect` |
| `….transfer_from(&spender, &from, &to, &amt)` | move `⟨t, from, to, amt⟩` (the spender does not affect custody) | `sacTransferFromOn_moveEffect`, `ozTransferFrom_moveEffect` |
| `….balance(&who)` | frame, and `bind := custody(t, who)` | `sacBalanceOn_spec`, `ozBalance_spec` |
| pool storage write, event, `require_auth` | frame | `storageSetOn_frame` (key is not a SAC balance key) |

Recognition rules:

* **Receiver type, per call site.** Each source call is matched, by its source
  lines, to one statically resolved call in the Charon LLBC. Its callee path
  includes the inherent impl's self type, and must be
  `soroban_sdk::token::TokenClient`, `soroban_sdk::token::StellarAssetClient` or
  a `stellar_tokens::fungible::…` client. Accept both a constructed receiver
  (`Client::new(&e, &t).m(..)`) and a bound one
  (`let c = Client::new(&e, &t); c.m(..)`). Struct names are never trusted: a
  `#[contractclient]` or `contractimport!` client is also called `Client`, may
  have a `transfer` method, and is not custody.
* **Every client call must be typed.** Any call on a `*Client` impl or a raw
  `invoke_contract` in the helper closure that is not a typed move, balance read
  or approval (`burn`, `mint`, `clawback`, `try_*`, another contract's client,
  a token call in a helper that stays opaque) declines the custody draft.
* **Operands.** `t`, `from` and `to` must resolve to an input argument, a
  stored field read earlier in the same method, or
  `e.current_contract_address()`. The last one is the pool, `pool` in Lean.
  `amt` must be an integer argument or a `let` over arguments and reads, the
  same expression subset as `map_drafts._expr`.
* **Out of scope, reported as unsupported:**
  * `try_transfer` and other `try_*` calls: on `Err` no move happens, so the
    method branches. That needs path conditions.
  * `mint`, `burn`, `clawback`: these change supply. They can later be moves
    to or from a virtual holder.
  * calls inside loops or helper calls;
  * a token operand that cannot be resolved statically;
  * muxed destinations;
  * anything that is not the SAC or the OpenZeppelin FungibleToken model.
    For example, a fee-on-transfer token delivers less than `amt`, which
    violates the move semantics.

## (b) Stating a draft per (record map, token key)

A candidate exists when a method commits a map `Map<Address, i128>`
(`map_drafts.program` already recognises the record side). It also needs at
least one `TokenCall` move whose token operand is an Address that also keys
the map: the same argument, the same stored field, or an alias of either.
The draft is:

```
∀ pre args t,
  (step pre args t).getD 0 - (pre t).getD 0 = custodyDelta (moves args) t pool
```

Here `step` is the record program `map_drafts.lean_program` already emits, and
`moves args` is the list of `Custody.Move`s built from the `TokenCall`
effects in order.

Records kept as separate fields (`reserve_a` with token `token_a`) are the
same draft with `t` restricted to the stored token fields. For each pair, the
field holding the amount and the field holding the token address come from the
constructor's writes.

Each draft carries these assumptions, in addition to those of `map_drafts`:

* The call site fixes the client interface, not the contract behind it. Token
  addresses are runtime arguments and are not checked. `checked_under_model`
  holds only if every token address is a SAC or an unmodified OpenZeppelin
  FungibleToken, so a successful call moves exactly `amt` (`MoveEffect`).
  Fee-on-transfer, rebasing, clawback-enabled or arbitrary SEP-41 tokens void it.
  The assumptions are also written into each `map-drafts/draft-*/report.json`.
* The pool is `e.current_contract_address()`. As an Address it may alias any
  argument, so the aliasing search includes it, with two exclusions:
  * It is never a token operand: a call to itself needs re-entry, which the
    host forbids.
  * It is never an address that `require_auth`s the call, *only if the Wasm
    exports no `__check_auth`*. Otherwise (or if the exports cannot be read)
    a pre-verified authorization entry can satisfy the pool's own
    `require_auth` in a child invocation without re-entry
    (`SorobanLean/Host/SignedAuthorization.lean`), so those addresses may
    alias it.
* Only the moves listed change the pool's custody within the call. This is the
  straight-line, no-helper subset.

## (c) Settling drafts with the library

The search and replay follow `map_drafts.discharge`.

1. **Counterexample search.** Encode tokens, holders and the pool as integers.
   Enumerate the aliasing partitions over Address arguments, stored token
   fields and the pool, as `_partitions` already does. Use the generic
   integer amounts. Then evaluate both sides: the record delta from
   `run_program`, and the custody delta by summing moves in Python with the
   same rule as `Custody.Move.delta`.
2. **Lean statement.** Emit
   `import SorobanLeanAeneas.Custody` and state the claim with
   `Custody.custodyDelta [⟨t₁, s₁, d₁, a₁⟩, …] t pool` over `Int` tokens and
   holders. For a refutation, state `¬ claim`.
3. **Proof.**
   * Holding: `intros; simp only [step, upd, Custody.custodyDelta,
     Custody.Move.delta, List.map, List.sum_cons, List.sum_nil]; repeat'
     split; all_goals (try simp_all) <;> (try omega)`. This is the existing
     script plus the custody unfoldings.
   * Refuted: instantiate the witness, as `map_drafts.proof` does.
4. **Interpretation of the verdict.** A checked draft concerns the extracted
   effect model. It transfers to an `EnvState` flow through
   `tracksCustody_of_trace`, once each `TokenCall` is bound to the
   corresponding bridge operation. Those are `sacTransferOn`,
   `sacTransferFromOn` and `sacBalanceOn` for SAC, or `FungibleToken.transfer`
   / `transferFrom` for OZ, with record writes as `storageSetOn`. The
   `CustodySac` fixture does exactly this for a swap.

### The canonical refutation: stale overwrite under token aliasing

A swap credits `reserves[t_in] += a` and debits `reserves[t_out] -= b`. If the
method reads both reserves before writing either, and `t_in` and `t_out` are
the same token, the second write overwrites the first. The record then moves
by `-b` while custody moves by `a - b`. This is
`Custody.staleSwapUpdate_breaks_tracking`, and at the flow level
`CustodySac.swapStale_not_tracking`. The search finds it in the partition that
merges `t_in` and `t_out`.

The read-after-write version tracks custody in every partition
(`freshSwapUpdate_tracks`, `swapFresh_tracks`). With distinct tokens the
stale version tracks too (`swapStale_tracks_of_distinct`).

Other shapes the same search refutes:
* crediting the gross amount when the pool also pays a fee out, which is a
  missing move;
* a debit on only one of two outbound paths;
* a double credit when `from` aliases the pool, since a self-move nets zero
  custody.

## Integration checklist, for when the CLI files are free

* `storage_effects.py` / `effect_records.py`: parse token-client receivers
  and emit `TokenCall`. Treat `balance` as a `Let` bound to a custody read.
* `state_candidates.py`: propose `record_tracks_custody` goals for
  (map field, token key) pairs as in (b).
* `map_drafts.py`: extend `program` with a `moves` list, `counterexample`
  with the custody side, and `claim`/`proof` as in (c). Reuse `_check`
  unchanged.
* Reports: add the three assumptions above to `ASSUMPTIONS` for custody drafts.

## What the library provides

`Custody.lean`, independent of any model:
* `Move`, `Move.delta`, `custodyDelta` (with `_nil`, `_cons`, `_append`);
* `MoveEffect`, `Frame`, `Step`, `Trace` (with `append` and the single-step
  constructors);
* `Trace.balance`;
* `TracksCustody`, `tracksCustody_of_trace`, `tracksCustody_iff_of_trace`,
  `TracksCustody.trans`, `reconciled_preserved`, `covered_preserved`;
* the swap and aliasing lemmas: `swapMoves`, `custodyDelta_swap`,
  `custodyDelta_swap_aliased`, `freshSwapUpdate_tracks`,
  `staleSwapUpdate_eq_fresh`, `staleSwapUpdate_aliased`,
  `staleSwapUpdate_breaks_tracking`, `stale_flow_not_tracking`;
* a concrete numeric example.

`CustodySac.lean`, the model instances:
* SAC through cross-contract calls: `sacBal`, `sacTransferOn_moveEffect`,
  `sacTransferFromOn` with `_elim` and `_moveEffect`, `sacBalanceOn` with
  `_spec`, and `storageSetOn_frame`;
* OZ: `ozBal`, `ozTransfer_moveEffect`, `ozTransferFrom_moveEffect`,
  `ozBalance_spec`;
* the fixture: `reserveCodec`, `reserveOf`, `swapFresh`, `swapStale`,
  `swapFresh_tracks`, `swapStale_not_tracking`, `swapStale_tracks_of_distinct`.

`SorobanLean/Host/StellarAsset.lean` gains `rawBalance_preserves_valueAt` and
`balance_preserves_valueAt`: the SAC `balance` call changes no stored value.

Limit: the fixture theorems assume the flow succeeds. A concrete successful
two-party swap would need `ConcreteWitness` steppers for the user and the pool
authorizing within one flow, and none exist yet. `Custody.lean` includes an
unconditional numeric instance of the counterexample.
