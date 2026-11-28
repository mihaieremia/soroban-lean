import NativeDispatchX2.SharedHost
import NativeWasmiHostCall.Call

namespace NativeDispatchX2.WasmiCall

open Aeneas.Std
open SorobanLean Host Wasm
open NativeDispatchX2.SharedHost (Caller StoreHost budgetCell ledgerCell meteringState getterHost runShared)
open NativeWasmiFuel.Bridge (meteringEnabled withFuel)
open NativeWasmiHostCall (Active Callback Frame Lookup Outcome Store)

abbrev WasmiStore := NativeWasmiFuel.Code.store.Store StoreHost
abbrev WasmiInstance := NativeWasmiFuel.Code.instance.Instance

/-- The machine keeps the fuel words separate so that block admission can
update them before entering the dispatcher. The remaining Store fields
are carried through unchanged by this representation. -/
def packStore (store : WasmiStore) : Store WasmiStore :=
  ⟨store, ⟨store.inner.fuel.remaining.bv, store.inner.fuel.total.bv⟩⟩

def unpackStore (store : Store WasmiStore) : WasmiStore :=
  withFuel store.data ⟨⟨store.fuel.remaining⟩, ⟨store.fuel.total⟩⟩

theorem unpack_pack_store (store : WasmiStore) : unpackStore (packStore store) = store := by
  rfl

def callerView (instances : Nat → WasmiInstance) (caller : NativeWasmiHostCall.Caller WasmiStore) :
    Caller :=
  ⟨⟨unpackStore caller.store⟩, caller.instanceId.map instances⟩

def projectStore (guest : Option LedgerContext.Info) (store : Store WasmiStore) : LedgerVmState :=
  projectState (meteringState ⟨⟨unpackStore store⟩, none⟩) guest

/-- The linked trampoline runs the checked shared-host dispatcher and
returns its raw i64 bits and next Store. The source model's callback is
total, so callers outside the proved dispatcher domain use an explicit
external continuation. The admitted call never takes that continuation. -/
def trampoline {Env : Type} (instances : Nat → WasmiInstance) (wire : Wire Env)
    (outside : Callback WasmiStore) : Callback WasmiStore := fun entry =>
  match (runShared (callerView instances entry) wire).match with
  | .ok (reply, final) =>
    (reply.map (fun word => Int64.ofUInt64 (UInt64.ofBitVec word)), packStore final.ctx.store)
  | _ => outside entry

def outcomeStore : Outcome WasmiStore → Store WasmiStore
  | .resume state => state.store
  | .trapped _ _ _ store => store

/-- The returned shared dispatcher receipt determines the same result,
meter, and fuel as the modeled x/2 import. The extracted dispatcher has
that observation too. -/
theorem dispatch_receipt {Env : Type} (caller : Caller) (wire : Wire Env)
    (guest : Option LedgerContext.Info) (enabled : meteringEnabled caller.ctx.store)
    (idle : (budgetCell caller.ctx.store.data).borrowCount = 0)
    (live : 0 < caller.ctx.store.data.strong)
    (room : caller.ctx.store.data.strong + NativeDispatchRc.Pinned.cloneStep <
      2 ^ NativeDispatchRc.Pinned.pointerWidth) :
    let before := meteringState caller
    let ledger := ledgerCell caller.ctx.store.data
    let costs := NativeBudget.Bridge.schedule before.cell.contents
    ∃ reply final,
      runShared caller wire = .ok (reply, final) ∧
      (ImportDispatch.run (ImportDispatch.ledgerU32 costs (ledgerResult ledger)) #[]).run
        (projectState before guest) = (reply, projectState (meteringState final) guest) ∧
      observeExtractedVersion before ledger guest =
        .ok (reply, projectState (meteringState final) guest) := by
  dsimp only
  have receipts := (SharedHost.observeShared_matches_receipts caller wire guest live room).trans
    (run_matches_modeled (meteringState caller) wrapFuelError wire
      (getterHost (ledgerCell caller.ctx.store.data)) (ledgerCell caller.ctx.store.data) guest enabled idle)
  have extracted := SharedHost.extracted_dispatcher_matches_shared_host caller wire guest enabled idle live room
  cases ran : runShared caller wire using Result.cases with
  | vis | div => simp [SharedHost.observeShared, ran] at receipts
  | ret returned =>
    rcases returned with ⟨reply, final⟩
    rw [ran] at receipts extracted
    simp only [SharedHost.observeShared, bind_ok] at receipts extracted
    refine ⟨reply, final, rfl, ?_, extracted⟩
    exact (Result.ok_injective receipts).symm

/-- Starting at a reached, linked x/2 Call, one Wasmi call boundary and
one Lean VM instruction agree without an assumed host reply. The
machine address, linker selection, and instance-handle map are supplied
by the loading and execution boundary. -/
theorem linked_x2_call {Env : Type} (wire : Wire Env)
    (m : Module) (limits : VM.LimitsConfig) (vm : VM.State LedgerVmState) (rest : List Instr)
    (imported : Import) (guest : Option LedgerContext.Info) (fallback : VM.Host LedgerVmState)
    (code : Array NativeWasmiHostCall.Instruction) (lookup : Lookup WasmiStore)
    (state : Active WasmiStore) (recursion maximum : Nat) (index : BitVec 32) (func tramp : Nat)
    (instances : Nat → WasmiInstance) (outside : Callback WasmiStore) (frameWords : List (BitVec 64))
    (continuation : Frame → List Instr)
    (isImport : index.toNat < m.imports.size) (foundImport : m.imports[index.toNat]? = some imported)
    (foundType : VM.functionType m index.toNat = .ok ⟨#[], some .i64⟩)
    (selected : GuestContext.operation imported = some .ledgerVersion)
    (instruction : code[state.frame.ip]? = some (.call index))
    (resolved : lookup.getFunc state.frame.instanceId index = some func)
    (entity : lookup.resolveFunc func = some (.hostI64 tramp))
    (closure : lookup.trampoline tramp = some (trampoline instances wire outside))
    (bounded : state.frame.ip + 1 < code.size) (callRoom : state.callers.length ≠ recursion)
    (valueRoom : state.values.live.length + 1 ≤ maximum)
    (stack : state.values.live = vm.frame.stack.map NativeWasmiHostCall.valueWord ++ frameWords)
    (address : continuation { state.frame with ip := state.frame.ip + 1 } = rest)
    (initial : vm.host = projectStore guest state.store)
    (enabled : meteringEnabled (unpackStore state.store))
    (idle : (budgetCell (unpackStore state.store).data).borrowCount = 0)
    (live : 0 < (unpackStore state.store).data.strong)
    (room : (unpackStore state.store).data.strong + NativeDispatchRc.Pinned.cloneStep <
      2 ^ NativeDispatchRc.Pinned.pointerWidth) :
    let caller := callerView instances ⟨state.store, some state.frame.instanceId⟩
    let before := meteringState caller
    let ledger := ledgerCell caller.ctx.store.data
    let host := ledgerVersionHost (NativeBudget.Bridge.schedule before.cell.contents) ledger fallback
    let vmBefore := { vm with frame := { vm.frame with code := .call index.toNat :: rest } }
    ∃ reply final out,
      runShared caller wire = .ok (reply, final) ∧
      observeExtractedVersion before ledger guest =
        .ok (reply, projectState (meteringState final) guest) ∧
      NativeWasmiHostCall.callStep code lookup state recursion maximum = some out ∧
      outcomeStore out = packStore final.ctx.store ∧
      NativeWasmiHostCall.Related frameWords (projectStore guest) (fun _ => vm.inst.memory)
        continuation out (VM.step m host limits vmBefore) ∧
      VM.step m host limits vmBefore =
        resumeLedgerCall vm rest reply (projectState (meteringState final) guest) := by
  let entry : NativeWasmiHostCall.Caller WasmiStore := ⟨state.store, some state.frame.instanceId⟩
  let caller := callerView instances entry
  let before := meteringState caller
  let ledger := ledgerCell caller.ctx.store.data
  let costs := NativeBudget.Bridge.schedule before.cell.contents
  let host := ledgerVersionHost costs ledger fallback
  obtain ⟨reply, final, ran, modeled, extracted⟩ := dispatch_receipt caller wire guest enabled idle live room
  have ranTrampoline : trampoline instances wire outside entry =
      (reply.map (fun word => Int64.ofUInt64 (UInt64.ofBitVec word)), packStore final.ctx.store) := by
    change (match (runShared caller wire).match with
      | .ok (value, next) => (value.map _, packStore next.ctx.store)
      | _ => outside entry) = _
    rw [ran, Result.match.ok]
  have vmResult : host imported #[] vm.inst.memory vm.host =
      ⟨reply.map (fun word => some (.i64 word)), vm.inst.memory,
        projectState (meteringState final) guest⟩ := by
    have modeledInput : vm.host = projectState before guest := initial
    simp only [host, ledgerVersionHost, selected, ite_true, Array.isEmpty_empty]
    rw [modeledInput]
    change (let (result, next) := (ImportDispatch.run
      (ImportDispatch.ledgerU32 costs (ledgerResult ledger)) #[]).run (projectState before guest)
      VM.HostReply.mk (result.map (fun word => some (Value.i64 word))) vm.inst.memory next) = _
    rw [modeled]
  have replyMatches : host imported #[] vm.inst.memory vm.host =
      let (result, nextStore) := trampoline instances wire outside entry
      ⟨result.map (fun value => some (Value.i64 (NativeWasmiHostCall.encodeI64 value))),
        vm.inst.memory, projectStore guest nextStore⟩ := by
    rw [ranTrampoline, vmResult]
    cases reply <;>
      simp [Except.map, NativeWasmiHostCall.encode_i64_word, projectStore, unpack_pack_store] <;> rfl
  obtain ⟨out, called, related⟩ := NativeWasmiHostCall.vm_call m host limits vm rest imported code lookup
    state recursion maximum index func tramp (trampoline instances wire outside) frameWords
    (projectStore guest) (fun _ => vm.inst.memory) continuation isImport foundImport foundType
    instruction resolved entity closure bounded callRoom valueRoom stack address replyMatches
  have nativeExact := NativeWasmiHostCall.linked_call code lookup state recursion maximum index func tramp
    (trampoline instances wire outside) instruction resolved entity closure bounded callRoom valueRoom
  dsimp only at nativeExact
  change (trampoline instances wire outside ⟨state.store, some state.frame.instanceId⟩) = _ at ranTrampoline
  rw [ranTrampoline, called] at nativeExact
  have storeExact : outcomeStore out = packStore final.ctx.store := by
    rw [Option.some.inj nativeExact]
    cases reply <;> rfl
  have vmExact := call_ledger_version m limits vm rest index.toNat imported costs ledger fallback
    isImport foundImport foundType selected
  dsimp only at vmExact
  have hostRun : (ImportDispatch.run (ImportDispatch.ledgerU32 costs (ledgerResult ledger)) #[]).run vm.host =
      (reply, projectState (meteringState final) guest) := by
    rw [initial]
    exact modeled
  rw [hostRun] at vmExact
  exact ⟨reply, final, out, ran, extracted, called, storeExact, related, vmExact⟩

end NativeDispatchX2.WasmiCall

#audit_soroban_theorem NativeDispatchX2.WasmiCall.unpack_pack_store
#audit_soroban_theorem NativeDispatchX2.WasmiCall.dispatch_receipt
#audit_soroban_theorem NativeDispatchX2.WasmiCall.linked_x2_call
