import SorobanLean

/-!
# A first Soroban Lean storage-model proof

`updateLimit` models the persistent-storage effect of a contract endpoint.
It uses the library's verified key and value codecs. The endpoint's caller
authorization is deliberately outside this small example. No Rust contract
source or deployed Wasm is linked to this model.
-/

namespace StorageUpdateExample

open SorobanLean.Host
open SorobanLean.SDK
open SorobanLean.SDK.StorageCodecs

/-- The `Limit` key encodes to a Soroban symbol. -/
def limitKey : KeyCodec Unit := KeyCodec.unitTag "Limit"

/-- A contract endpoint that replaces one persistent limit. -/
def updateLimit (ctx : LedgerState.Context) (state : LedgerState.State)
    (newLimit : UInt32) : Except HostError (Unit × LedgerState.State) := do
  let next ← ledgerSet ctx state .persistent limitKey ValCodec.u32 () newLimit
  return ((), next)

/-- A writable footprint gives the endpoint a real successful execution. -/
theorem updateLimit_can_succeed (ctx : LedgerState.Context)
    (state : LedgerState.State) (newLimit : UInt32)
    (hWrite : ctx.storage.footprint
      (ctx.storage.slot .persistent (limitKey.encode ())) = some .readWrite) :
    ∃ next, updateLimit ctx state newLimit = .ok ((), next) := by
  have hAccess : Storage.enforce ctx.storage
      (ctx.storage.slot .persistent (limitKey.encode ())) .readWrite = .ok () := by
    simp [Storage.enforce, Storage.Access.permits, hWrite]
  unfold updateLimit ledgerSet
  rw [SorobanLean.SDK.Storage.set_spec,
    SorobanLean.Host.Storage.put_contract_data_spec]
  simp only [toStorageCodec] at *
  rw [hAccess]
  exact ⟨_, rfl⟩

/-- A successful update is visible to the next storage read. -/
theorem updateLimit_reads_back (ctx : LedgerState.Context)
    (state next : LedgerState.State) (newLimit : UInt32)
    (hUpdate : updateLimit ctx state newLimit = .ok ((), next)) :
    ledgerGet ctx next .persistent limitKey ValCodec.u32 () =
      .ok (some newLimit) := by
  unfold updateLimit at hUpdate
  obtain ⟨stored, hSet, hDone⟩ := successfulBind hUpdate
  cases hDone
  exact ledgerGet_after_ledgerSet_same ctx state next .persistent
    limitKey ValCodec.u32 () newLimit hSet

/-- The endpoint cannot change a different storage slot. -/
theorem updateLimit_preserves_other_slot (ctx : LedgerState.Context)
    (state next : LedgerState.State) (newLimit : UInt32)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (hOther : slot ≠ ctx.storage.slot .persistent (limitKey.encode ()))
    (hUpdate : updateLimit ctx state newLimit = .ok ((), next)) :
    next.store slot = state.store slot := by
  unfold updateLimit at hUpdate
  obtain ⟨stored, hSet, hDone⟩ := successfulBind hUpdate
  cases hDone
  exact ledgerSet_preserves_other_slot ctx state next .persistent
    limitKey ValCodec.u32 () newLimit hSet slot hOther

/-- If the storage operation fails, the transaction commits no state. -/
theorem updateLimit_failure_rolls_back (ctx : LedgerState.Context)
    (state : LedgerState.State) (newLimit : UInt32) (err : HostError)
    (hFailure : updateLimit ctx state newLimit = .error err) :
    LedgerState.runAtomic (updateLimit ctx) state newLimit =
      (.error err, state) :=
  LedgerState.runAtomic_error hFailure

/-- In two successful updates, the next call reads the second committed value. -/
theorem two_updates_read_last (ctx : LedgerState.Context)
    (start middle finish : LedgerState.State) (first second : UInt32)
    (_hFirst : updateLimit ctx start first = .ok ((), middle))
    (hSecond : updateLimit ctx middle second = .ok ((), finish)) :
    ledgerGet ctx finish .persistent limitKey ValCodec.u32 () =
      .ok (some second) :=
  updateLimit_reads_back ctx middle finish second hSecond

#assert_module_standard_axioms

end StorageUpdateExample
