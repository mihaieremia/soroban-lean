import SorobanLean.SDK.Invocation

/-! Executable reference cases for the decoded Protocol 30 model.
    No Rust dispatch, VM, authorization signatures or fee schedule are assumed verified. -/

namespace InvocationTests
open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.Invocation SorobanLean.SDK.StorageCodecs

def parent : Auth.Invocation RuntimeVal := ⟨1, "parent", []⟩
def child : Auth.Invocation RuntimeVal := ⟨2, "record", [.u32 42]⟩
def info : LedgerContext.Info := ⟨30,100,1234,Vector.replicate 32 0,1000⟩

def ctx : Context :=
  { storage := ⟨1, fun _ => some .readWrite, 119, 199⟩
    ttlContext := ⟨(), fun _ => none, 119, 199⟩
    ledgerInfo := some info
    time := ⟨100,1099⟩
    source := 3 }

theorem consistent : ctx.Consistent := by
  refine ⟨rfl, rfl, fun i h => ?_, ?_, ?_⟩
  · cases h; exact ⟨rfl, rfl⟩
  · intro _ h; cases h
  · intro _ h; cases h

def key : RuntimeVal := .u32 7
def slot (id : Auth.ContractId) : Storage.Slot Auth.ContractId RuntimeVal :=
  ⟨id, .persistent, key⟩

def prior : Events.ContractEvent := ⟨1, [], .void, false, true⟩
def recorded : Events.ContractEvent := ⟨2, [key], .u32 42, false, true⟩
def initial : State :=
  { store := Storage.updateSlot (fun _ => none) (slot 1) (some ⟨.u32 8, some 900⟩)
    auth := SourceAccountAuth.State.start 3 parent []
    contractTtl := fun _ => none
    events := #[prior] }

def record (context : Context) : Action RuntimeVal := do
  requireAuth context (.contract 1)
  persistentSet context KeyCodec.u32 ValCodec.u32 7 42
  publish context [key] (.u32 42)
  return .u32 42

theorem success :
    let (result, after) := (invoke ctx child record).run initial
    result = .ok (.u32 42) ∧ after.store (slot 2) = some ⟨.u32 42, some 199⟩ ∧
    after.store (slot 1) = some ⟨.u32 8, some 900⟩ ∧ after.activeFrames = [parent] ∧
    Events.Buffer.contractEvents after.events = [prior, recorded] := by
  refine ⟨rfl, ?_, ?_, rfl, rfl⟩
  · exact Storage.update_slot_same initial.store (slot 2)
      (some ⟨.u32 42, (initial.store (slot 2)).elim (some 199) Storage.Entry.liveUntilLedger⟩) |>.trans
      (by simp [initial, Storage.updateSlot, slot])
  · change Storage.updateSlot initial.store (slot 2)
      (some ⟨.u32 42, (initial.store (slot 2)).elim (some 199) Storage.Entry.liveUntilLedger⟩)
      (slot 1) = _
    simp [initial, Storage.updateSlot, slot]

theorem overwrite :
    let (result, after) := (persistentSet ctx KeyCodec.u32 ValCodec.u32 7 99).run initial
    result = .ok () ∧ Storage.ttlAt after.store (slot 1) = some 900 ∧
    (persistentGet ctx KeyCodec.u32 ValCodec.u32 7).run after = (.ok (some 99), after) := by
  obtain ⟨after, saved, read, ttl, _⟩ :=
    persistent_write ctx initial KeyCodec.u32 ValCodec.u32 7 99 rfl rfl
  rw [saved]
  refine ⟨rfl, ?_, read⟩
  have old : initial.store (slot 1) = some ⟨.u32 8, some 900⟩ := by simp [initial]
  exact ttl.trans (by change (initial.store (slot 1)).elim _ _ = _; rw [old]; rfl)

def reject (_ : RuntimeVal) : Action RuntimeVal := throw (.contractError 17)

theorem parent_rejects :
    let (result, after) := runTx (invoke ctx child record >>= reject) initial
    result = .error (.contractError 17) ∧ Rollback initial after ∧
    after.events.toList = [prior, {recorded with inSuccessfulCall := false}] := by
  exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem child_rejects :
    let (result, after) := (tryInvoke ctx child (fun c => record c >>= reject)).run initial
    result = .ok (.error ⟨0,17⟩) ∧ Rollback initial after ∧
    after.events.toList = [prior, {recorded with inSuccessfulCall := false}] := by
  exact ⟨rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem no_grant :
    let deny := fun c => requireAuth c (.contract 9) *> record c
    let (result, after) := (invoke ctx child deny).run initial
    result = .error (.hostError 9 6) ∧ after.store (slot 2) = none ∧ after.events = #[prior] :=
  ⟨rfl, rfl, rfl⟩

theorem read_only :
    let limited := {ctx with storage.footprint := fun _ => some .readOnly}
    let (result, after) := (tryInvoke limited child record).run initial
    result = .error (.hostError 3 5) ∧ after.store (slot 2) = none ∧ after.events = #[prior] :=
  ⟨rfl, rfl, rfl⟩

end InvocationTests
#assert_module_standard_axioms
