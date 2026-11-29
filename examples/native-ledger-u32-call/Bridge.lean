import NativeDispatchLedgerGetters.Dispatch
import NativeDispatchX2.WasmiCall

namespace NativeLedgerU32Call

open Aeneas.Std
open SorobanLean Host Wasm
open NativeDispatchX2
open NativeDispatchX2.SharedHost (Caller StoreHost BudgetCell LedgerCell Reply budgetCell ledgerCell meteringState)
open NativeDispatchX2.WasmiCall (WasmiStore WasmiInstance packStore unpackStore unpack_pack_store
  projectStore callerView outcomeStore)
open NativeWasmiFuel.Bridge (meteringEnabled)
open NativeWasmiHostCall (Active Callback Frame Lookup Outcome)

inductive Family where
  | version
  | getter (kind : NativeDispatchLedgerGetters.Getter)

def Family.operation : Family → GuestContext.Operation
  | .version => .ledgerVersion
  | .getter .sequence => .ledgerSequence
  | .getter .maxLiveUntil => .maxLiveUntilLedger

def Family.field : Family → String
  | .version => "2"
  | .getter .sequence => "3"
  | .getter .maxLiveUntil => "8"

def Family.result : Family → LedgerCell → Except LedgerContext.Error (BitVec 32)
  | .version => ledgerResult
  | .getter kind => NativeDispatchLedgerGetters.ledgerResult kind

def Family.runShared {Env : Type} (family : Family) (caller : Caller) (wire : Wire Env) :
    Result (Reply × Caller) :=
  match family with
  | .version => NativeDispatchX2.SharedHost.runShared caller wire
  | .getter kind => NativeDispatchLedgerGetters.runShared caller wire kind

def Family.observeExtracted (family : Family) (state : Metering.State StoreHost) (ledger : LedgerCell)
    (guest : Option LedgerContext.Info) : Result (Reply × LedgerVmState) :=
  match family with
  | .version => observeExtractedVersion state ledger guest
  | .getter kind => NativeDispatchLedgerGetters.observeExtracted kind ledger
    (NativeBudget.Bridge.schedule state.cell.contents) (projectState state guest)

theorem pinned_import (family : Family) (imported : Import) :
    GuestContext.operation { imported with moduleName := "x", fieldName := family.field } =
      some family.operation := by
  cases family with
  | version => rfl
  | getter kind => cases kind <;> rfl

def hostFor (family : Family) (costs : Budget.Schedule) (ledger : LedgerCell)
    (fallback : VM.Host LedgerVmState) : VM.Host LedgerVmState := fun imported args memory state =>
  if GuestContext.operation imported = some family.operation then
    if args.isEmpty then
      let (reply, next) := (ImportDispatch.run (ImportDispatch.ledgerU32 costs (family.result ledger)) #[]).run state
      ⟨reply.map (fun word => some (.i64 word)), memory, next⟩
    else ⟨.error .typeMismatch, memory, state⟩
  else fallback imported args memory state

theorem modeled_call (family : Family) (m : Module) (limits : VM.LimitsConfig)
    (state : VM.State LedgerVmState) (rest : List Instr) (index : Nat)
    (imported : Import) (costs : Budget.Schedule) (ledger : LedgerCell)
    (fallback : VM.Host LedgerVmState) (isImport : index < m.imports.size)
    (foundImport : m.imports[index]? = some imported)
    (foundType : VM.functionType m index = .ok ⟨#[], some .i64⟩)
    (selected : GuestContext.operation imported = some family.operation) :
    let before := { state with frame := { state.frame with code := .call index :: rest } }
    let (reply, next) := (ImportDispatch.run (ImportDispatch.ledgerU32 costs (family.result ledger)) #[]).run state.host
    VM.step m (hostFor family costs ledger fallback) limits before = resumeLedgerCall state rest reply next := by
  dsimp only
  rcases dispatched : (ImportDispatch.run (ImportDispatch.ledgerU32 costs (family.result ledger)) #[]).run state.host
    with ⟨reply, next⟩
  rw [VM.call_import_step m _ limits state rest index _ imported isImport foundImport foundType]
  cases reply <;> simp [hostFor, selected, dispatched, resumeLedgerCall, Except.map, Wasm.Value.type]

/-- The three native getters share the same metered U32 return at the linked
    call boundary. Each result comes from its own checked ledger getter. -/
theorem dispatch_receipt {Env : Type} (family : Family) (caller : Caller) (wire : Wire Env)
    (guest : Option LedgerContext.Info) (enabled : meteringEnabled caller.ctx.store)
    (idle : (budgetCell caller.ctx.store.data).borrowCount = 0)
    (live : 0 < caller.ctx.store.data.strong)
    (room : caller.ctx.store.data.strong + NativeDispatchRc.Pinned.cloneStep <
      2 ^ NativeDispatchRc.Pinned.pointerWidth) :
    let before := meteringState caller
    let ledger := ledgerCell caller.ctx.store.data
    let costs := NativeBudget.Bridge.schedule before.cell.contents
    ∃ reply final,
      family.runShared caller wire = .ok (reply, final) ∧
      (ImportDispatch.run (ImportDispatch.ledgerU32 costs (family.result ledger)) #[]).run
        (projectState before guest) = (reply, projectState (meteringState final) guest) ∧
      family.observeExtracted before ledger guest = .ok (reply, projectState (meteringState final) guest) := by
  cases family with
  | version =>
    exact NativeDispatchX2.WasmiCall.dispatch_receipt caller wire guest enabled idle live room
  | getter kind =>
    let before := meteringState caller
    let ledger := ledgerCell caller.ctx.store.data
    have native := NativeDispatchLedgerGetters.extracted_matches_shared_host caller wire kind guest enabled idle live room
    have modeled := NativeDispatchLedgerGetters.extracted_matches_modeled kind ledger
      (NativeBudget.Bridge.schedule before.cell.contents) (projectState before guest)
    have compared := native.symm.trans modeled
    cases ran : NativeDispatchLedgerGetters.runShared caller wire kind using Result.cases with
    | vis | div =>
      simp [NativeDispatchX2.SharedHost.observeShared, ran] at compared
    | ret returned =>
      rcases returned with ⟨reply, final⟩
      rw [ran] at native
      simp only [NativeDispatchX2.SharedHost.observeShared, bind_ok] at native
      refine ⟨reply, final, ran, ?_, native⟩
      exact Result.ok_injective (modeled.symm.trans native)

/-- The registered trampoline publishes exactly the derived raw i64 return
    or trap and threads the written-back shared Host and caller fuel. -/
def trampoline {Env : Type} (family : Family) (instances : Nat → WasmiInstance) (wire : Wire Env)
    (outside : Callback WasmiStore) : Callback WasmiStore := fun entry =>
  match (family.runShared (callerView instances entry) wire).match with
  | .ok (reply, final) =>
    (reply.map (fun word => Int64.ofUInt64 (UInt64.ofBitVec word)), packStore final.ctx.store)
  | _ => outside entry

theorem linked_call {Env : Type} (family : Family) (wire : Wire Env)
    (m : Module) (limits : VM.LimitsConfig) (vm : VM.State LedgerVmState) (rest : List Instr)
    (imported : Import) (guest : Option LedgerContext.Info) (fallback : VM.Host LedgerVmState)
    (code : Array NativeWasmiHostCall.Instruction) (lookup : Lookup WasmiStore)
    (state : Active WasmiStore) (recursion maximum : Nat) (index : BitVec 32) (func tramp : Nat)
    (instances : Nat → WasmiInstance) (outside : Callback WasmiStore) (frameWords : List (BitVec 64))
    (continuation : Frame → List Instr)
    (isImport : index.toNat < m.imports.size) (foundImport : m.imports[index.toNat]? = some imported)
    (foundType : VM.functionType m index.toNat = .ok ⟨#[], some .i64⟩)
    (selected : GuestContext.operation imported = some family.operation)
    (instruction : code[state.frame.ip]? = some (.call index))
    (resolved : lookup.getFunc state.frame.instanceId index = some func)
    (entity : lookup.resolveFunc func = some (.hostI64 tramp))
    (closure : lookup.trampoline tramp = some (trampoline family instances wire outside))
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
    let vmHost := hostFor family (NativeBudget.Bridge.schedule before.cell.contents) ledger fallback
    let vmBefore := { vm with frame := { vm.frame with code := .call index.toNat :: rest } }
    ∃ reply final out,
      family.runShared caller wire = .ok (reply, final) ∧
      family.observeExtracted before ledger guest =
        .ok (reply, projectState (meteringState final) guest) ∧
      NativeWasmiHostCall.callStep code lookup state recursion maximum = some out ∧
      outcomeStore out = packStore final.ctx.store ∧
      NativeWasmiHostCall.Related frameWords (projectStore guest) (fun _ => vm.inst.memory)
        continuation out (VM.step m vmHost limits vmBefore) ∧
      VM.step m vmHost limits vmBefore =
        resumeLedgerCall vm rest reply (projectState (meteringState final) guest) := by
  let entry : NativeWasmiHostCall.Caller WasmiStore := ⟨state.store, some state.frame.instanceId⟩
  let caller := callerView instances entry
  let before := meteringState caller
  let ledger := ledgerCell caller.ctx.store.data
  let costs := NativeBudget.Bridge.schedule before.cell.contents
  let vmHost := hostFor family costs ledger fallback
  obtain ⟨reply, final, ran, modeled, extracted⟩ := dispatch_receipt family caller wire guest enabled idle live room
  have ranTrampoline : trampoline family instances wire outside entry =
      (reply.map (fun word => Int64.ofUInt64 (UInt64.ofBitVec word)), packStore final.ctx.store) := by
    change (match (family.runShared caller wire).match with
      | .ok (value, next) => (value.map _, packStore next.ctx.store)
      | _ => outside entry) = _
    rw [ran, Result.match.ok]
  have vmResult : vmHost imported #[] vm.inst.memory vm.host =
      ⟨reply.map (fun word => some (.i64 word)), vm.inst.memory,
        projectState (meteringState final) guest⟩ := by
    have modeledInput : vm.host = projectState before guest := initial
    simp only [vmHost, hostFor, selected, ite_true, Array.isEmpty_empty]
    rw [modeledInput]
    change (let (result, next) := (ImportDispatch.run
      (ImportDispatch.ledgerU32 costs (family.result ledger)) #[]).run (projectState before guest)
      VM.HostReply.mk (result.map (fun word => some (Value.i64 word))) vm.inst.memory next) = _
    rw [modeled]
  have replyMatches : vmHost imported #[] vm.inst.memory vm.host =
      let (result, nextStore) := trampoline family instances wire outside entry
      ⟨result.map (fun value => some (Value.i64 (NativeWasmiHostCall.encodeI64 value))),
        vm.inst.memory, projectStore guest nextStore⟩ := by
    rw [ranTrampoline, vmResult]
    cases reply <;>
      simp [Except.map, NativeWasmiHostCall.encode_i64_word, projectStore, unpack_pack_store] <;> rfl
  obtain ⟨out, called, related⟩ := NativeWasmiHostCall.vm_call m vmHost limits vm rest imported code lookup
    state recursion maximum index func tramp (trampoline family instances wire outside) frameWords
    (projectStore guest) (fun _ => vm.inst.memory) continuation isImport foundImport foundType
    instruction resolved entity closure bounded callRoom valueRoom stack address replyMatches
  have nativeExact := NativeWasmiHostCall.linked_call code lookup state recursion maximum index func tramp
    (trampoline family instances wire outside) instruction resolved entity closure bounded callRoom valueRoom
  dsimp only at nativeExact
  change (trampoline family instances wire outside ⟨state.store, some state.frame.instanceId⟩) = _ at ranTrampoline
  rw [ranTrampoline, called] at nativeExact
  have storeExact : outcomeStore out = packStore final.ctx.store := by
    rw [Option.some.inj nativeExact]
    cases reply <;> rfl
  have vmExact := modeled_call family m limits vm rest index.toNat imported costs ledger fallback
    isImport foundImport foundType selected
  dsimp only at vmExact
  have hostRun : (ImportDispatch.run (ImportDispatch.ledgerU32 costs (family.result ledger)) #[]).run vm.host =
      (reply, projectState (meteringState final) guest) := by
    rw [initial]
    exact modeled
  rw [hostRun] at vmExact
  exact ⟨reply, final, out, ran, extracted, called, storeExact, related, vmExact⟩


end NativeLedgerU32Call

#audit_soroban_theorem NativeLedgerU32Call.pinned_import
#audit_soroban_theorem NativeLedgerU32Call.modeled_call
#audit_soroban_theorem NativeLedgerU32Call.dispatch_receipt
#audit_soroban_theorem NativeLedgerU32Call.linked_call
