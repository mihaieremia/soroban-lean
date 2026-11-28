import StoragePut.Code.Effects
import SorobanLean.Host.Transaction

namespace StoragePut.Bridge

open Aeneas.Std (Result U64)
open SorobanLean.Host
open StoragePut.Code

private theorem stateful_put_spec (env : soroban_sdk.env.Env) (kind key value : U64)
    (store : GuestStorage.Store) :
    (StorageLedger.putM SourceStorage.writeEffect env kind key value).run store =
      match SourceStorage.storageKind kind with
      | none => .fail .panic
      | some durability =>
        match SorobanLean.SDK.Storage.set env.context store durability SourceStorage.codec key value with
        | .error _ => .fail .panic
        | .ok next => .ok (value, next) := by
  change Aeneas.Std.bind ((SourceStorage.writeEffect env kind key value).run store)
    (fun result => .ok (value, result.2)) = _
  cases hkind : SourceStorage.storageKind kind with
  | none => simp [StateT.run, SourceStorage.writeEffect, hkind]
  | some durability =>
    cases hset : SorobanLean.SDK.Storage.set env.context store durability SourceStorage.codec key value <;>
      simp [StateT.run, SourceStorage.writeEffect, hkind, hset]

/-- For a valid storage selector and writable slot, stateful extracted `put`
    returns its input, writes the selected slot, and preserves all other slots.
    Existing entries retain their TTL. New entries receive the modeled TTL for
    their durability. -/
theorem put_storage_matches_host (env : soroban_sdk.env.Env) (kind key value : U64)
    (store : GuestStorage.Store) (durability : Storage.Durability)
    (hkind : SourceStorage.storageKind kind = some durability)
    (haccess : Storage.enforce env.context (env.context.slot durability key.bv) .readWrite = .ok ()) :
    let slot := env.context.slot durability key.bv
    ∃ next : GuestStorage.Store,
      (StorageLedger.putM SourceStorage.writeEffect env kind key value).run store =
        .ok (value, next) ∧
      Storage.valueAt next slot = some value.bv ∧
      Storage.ttlAt next slot =
        (store slot).elim (env.context.ttlForNewEntry durability) Storage.Entry.liveUntilLedger ∧
      ∀ other, other ≠ slot → next other = store other := by
  have hset : ∃ next, Storage.putContractData env.context store durability key.bv value.bv =
      .ok next := by
    rw [Storage.put_contract_data_spec, haccess]
    exact ⟨_, rfl⟩
  obtain ⟨next, hset⟩ := hset
  refine ⟨next, ?_, Storage.put_contract_data_effect env.context store next durability key.bv
    value.bv hset⟩
  have hcodec : SorobanLean.SDK.Storage.set env.context store durability SourceStorage.codec key value =
      .ok next := hset
  simp [stateful_put_spec, hkind, hcodec]

/-- The original extracted `put` observes the result at the modeled starting
    ledger. The stateful lift exposes the ledger that this specialization
    erases. -/
theorem put_source_erasure (env : soroban_sdk.env.Env) (kind key value : U64) :
    StorageLedger.put env kind key value = (do
      let (returned, _) ←
        (StorageLedger.putM SourceStorage.writeEffect env kind key value).run env.initialStore
      pure returned :
      Result U64) := by
  rw [← StorageLedger.putM_source]
  rw [stateful_put_spec]
  change Aeneas.Std.bind
    (Aeneas.Std.bind ((SourceStorage.writeEffect env kind key value).run env.initialStore)
      (fun written => .ok written.1))
    (fun _ => .ok value) = _
  cases hkind : SourceStorage.storageKind kind with
  | none => simp [StateT.run, SourceStorage.writeEffect, hkind]
  | some durability =>
    cases hset : SorobanLean.SDK.Storage.set env.context env.initialStore durability
        SourceStorage.codec key value with
    | error _ => simp [StateT.run, SourceStorage.writeEffect, hkind, hset]
    | ok _ => simp [StateT.run, SourceStorage.writeEffect, hkind, hset]; rfl

private def invocation (effect : StateT GuestStorage.Store Result U64)
    (store : GuestStorage.Store) : Except (Option Aeneas.Std.Error) (U64 × GuestStorage.Store) :=
  match (effect.run store).match with
  | .ok result => .ok result
  | .vis (.fail error) _ => .error (some error)
  | .div => .error none

/-- An invalid selector or rejected storage write fails the extracted call
    and leaves every slot of the invocation's starting ledger intact. -/
theorem put_failure_rolls_back (env : soroban_sdk.env.Env) (kind key value : U64)
    (store : GuestStorage.Store)
    (failure : SourceStorage.storageKind kind = none ∨
      ∃ durability error,
        SourceStorage.storageKind kind = some durability ∧
        Storage.enforce env.context (env.context.slot durability key.bv) .readWrite = .error error) :
    Transaction.step (fun state (_ : Unit) =>
      invocation (StorageLedger.putM SourceStorage.writeEffect env kind key value) state) store () =
      (.error (some .panic), store) := by
  apply Transaction.step_error
  rcases failure with hkind | ⟨durability, error, hkind, haccess⟩
  · simp [invocation, stateful_put_spec, hkind]
  · have hset : SorobanLean.SDK.Storage.set env.context store durability SourceStorage.codec key value =
        .error error := by
      change Storage.putContractData env.context store durability key.bv value.bv = .error error
      rw [Storage.put_contract_data_spec, haccess]
    simp [invocation, stateful_put_spec, hkind, hset]

/-- Under valid write access, the extracted helper produces a tentative write
    before the source panic. The modeled transaction retains its input ledger. -/
theorem put_then_panic_rolls_back (env : soroban_sdk.env.Env) (kind key value : U64)
    (store : GuestStorage.Store) (durability : Storage.Durability)
    (hkind : SourceStorage.storageKind kind = some durability)
    (haccess : Storage.enforce env.context (env.context.slot durability key.bv) .readWrite = .ok ()) :
    let failEffect := fun (error : Aeneas.Std.Error) (_ : GuestStorage.Store) =>
      (Result.fail error : Result (U64 × GuestStorage.Store))
    let action := StorageLedger.put_then_panicM SourceStorage.writeEffect failEffect env kind key value
    ∃ tentative : GuestStorage.Store,
      (SourceStorage.writeEffect env kind key value).run store = .ok ((), tentative) ∧
      Storage.valueAt tentative (env.context.slot durability key.bv) = some value.bv ∧
      Transaction.step (fun state (_ : Unit) => invocation action state) store () =
        (.error (some .panic), store) := by
  have hset : ∃ next, Storage.putContractData env.context store durability key.bv value.bv =
      .ok next := by
    rw [Storage.put_contract_data_spec, haccess]
    exact ⟨_, rfl⟩
  obtain ⟨tentative, hset⟩ := hset
  have hcodec : SorobanLean.SDK.Storage.set env.context store durability SourceStorage.codec key value =
      .ok tentative := hset
  have hwrite : (SourceStorage.writeEffect env kind key value).run store = .ok ((), tentative) := by
    simp [StateT.run, SourceStorage.writeEffect, hkind, hcodec]
  refine ⟨tentative, hwrite, (Storage.put_contract_data_effect env.context store tentative
    durability key.bv value.bv hset).1, ?_⟩
  apply Transaction.step_error
  have hfail : (StorageLedger.put_then_panicM SourceStorage.writeEffect
      (fun error _ => .fail error) env kind key value).run store = .fail .panic := by
    change Aeneas.Std.bind ((SourceStorage.writeEffect env kind key value).run store)
      (fun _ => .fail .panic) = _
    simp [hwrite]
  simp [invocation, hfail]

end StoragePut.Bridge
