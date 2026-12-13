import SorobanLean.SDK.UpdateHistory

/-! Compare the synthetic contract in effectful-storage/lib.rs, including the
    values read after a closure performs a same-key write. -/
namespace EffectfulStorageTests

open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.Invocation SorobanLean.SDK.StorageCodecs SorobanLean.SDK.EffectfulStorage

def ctx : Context :=
  { storage := ⟨1, fun _ => some .readWrite, 119, 199⟩
    ttlContext := ⟨(), fun _ => none, 119, 199⟩
    ledgerInfo := some ⟨30,100,1234,Vector.replicate 32 0,1000⟩
    time := ⟨100,1099⟩
    source := 3 }

def initial : State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start 3 ⟨1, "exercise", []⟩ []
    contractTtl := fun _ => none
    events := #[] }

def write := persistentSet ctx KeyCodec.u32 ValCodec.u32
def load := persistentGet ctx KeyCodec.u32 ValCodec.u32

def exercise : Action (UInt32 × UInt32 × UInt32 × UInt32 × UInt32 × UInt32) := do
  write 7 8
  let value ← update ctx .persistent KeyCodec.u32 ValCodec.u32 7 fun old => do
    write 7 21
    write 9 32
    let some n := old | throw (.contractError 1)
    return n + 1
  let some saved ← load 7 | throw (.contractError 2)
  let some other ← load 9 | throw (.contractError 3)
  let rejected ← tryUpdate ctx .persistent KeyCodec.u32 ValCodec.u32 7 fun old => do
    write 7 43
    let some n := old | throw (.contractError 4)
    return .error n
  let .error 9 := rejected | throw (.contractError 5)
  let some retained ← load 7 | throw (.contractError 6)
  let temporary ← update ctx .temporary KeyCodec.u32 ValCodec.u32 7 fun old =>
    pure (old.getD 0 + 2)
  let .ok instanceValue ← tryUpdate (ε := UInt32) ctx .instance KeyCodec.u32 ValCodec.u32 7
    (fun old => pure (.ok (old.getD 0 + 3))) | throw (.contractError 7)
  return (value, saved, other, retained, temporary, instanceValue)

theorem sdk_values :
    (runTx exercise initial).1 = .ok (9, 9, 32, 43, 2, 3) := by
  have observed : (runTx exercise initial).1.toOption = some (9, 9, 32, 43, 2, 3) := by
    decide +kernel
  cases h : (runTx exercise initial).1 <;> simp [h, Except.toOption] at observed ⊢
  exact observed

theorem post_storage :
    let after := (runTx exercise initial).2
    after.store ⟨1, .persistent, .u32 7⟩ = some ⟨.u32 43, some 199⟩ ∧
    after.store ⟨1, .persistent, .u32 9⟩ = some ⟨.u32 32, some 199⟩ ∧
    after.store ⟨1, .temporary, .u32 7⟩ = some ⟨.u32 2, some 119⟩ ∧
    after.store ⟨1, .instance, .u32 7⟩ = some ⟨.u32 3, none⟩ := by
  decide +kernel

def emitThenFail : Action (Except UInt32 UInt32) :=
  tryUpdate ctx .persistent KeyCodec.u32 ValCodec.u32 7 fun _ => do
    write 9 1
    publish ctx [] (.u32 9)
    throw (.contractError 17)

theorem trap_rollback :
    let (result, after) := runTx emitThenFail initial
    result = .error (.contractError 17) ∧ Rollback initial after ∧
    after.events.toList = [⟨1, [], .u32 9, false, false⟩] :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem write_denied :
    let readOnly := {ctx with storage.footprint := fun _ => some .readOnly}
    let body := update readOnly .persistent KeyCodec.u32 ValCodec.u32 7 fun _ => do
      publish readOnly [] (.u32 10)
      return 1
    let (result, after) := runTx body initial
    result = .error (.hostError 3 5) ∧ Rollback initial after ∧
    after.events.toList = [⟨1, [], .u32 10, false, false⟩] :=
  ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem denied_read_skips_callback :
    let denied := {ctx with storage.footprint := fun _ => none}
    let body := tryUpdate (ε := Unit) denied .temporary KeyCodec.u32 ValCodec.u32 7 fun _ => do
      publish denied [] (.u32 11)
      return .ok 4
    body.run initial = (.error (.hostError 3 5), initial) := by rfl

open SorobanLean.SDK.UpdateHistory

def request (f : Option UInt32 → Action (Except UInt32 UInt32)) : Request UInt32 UInt32 UInt32 :=
  ⟨ctx, .persistent, KeyCodec.u32, ValCodec.u32, 7, f⟩

def sequence : List (Request UInt32 UInt32 UInt32) :=
  [request (fun _ => pure (.ok 8)),
   request (fun old => do
     write 7 43
     return .error (old.getD 0)),
   request (fun _ => do
     write 7 99
     throw (.contractError 17)),
   request (fun old => pure (.ok (old.getD 0 + 1)))]

deriving instance DecidableEq for Except

theorem mixed_history :
    let (outputs, finalState) := SorobanLean.SDK.UpdateHistory.run sequence initial
    outputs = [.ok (.ok 8), .ok (.error 8), .error (.contractError 17), .ok (.ok 44)] ∧
    finalState.store ⟨1, .persistent, .u32 7⟩ = some ⟨.u32 44, some 199⟩ := by
  decide +kernel

end EffectfulStorageTests
#assert_module_standard_axioms
