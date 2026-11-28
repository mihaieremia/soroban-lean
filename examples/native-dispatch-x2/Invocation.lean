import NativeDispatchX2.WasmiCall
import NativeDispatchX2.FinalSettlement

namespace NativeDispatchX2.Invocation

open Aeneas.Std
open SorobanLean.Wasm (Trap)
open NativeDispatchX2.WasmiCall (WasmiInstance WasmiStore callerView outcomeStore packStore trampoline unpackStore)
open NativeDispatchX2.SharedHost (budgetCell ledgerCell meteringState runShared writeBudget)
open NativeDispatchX2.FinalSettlement (CallResult ExportResult finish pendingCall)
open NativeWasmiHostCall (Active Callback Entity FuncIndex Instruction Lookup Outcome Store callStep consumeBlock)
open NativeWasmiFuel.Code.store (Fuel)

def chargeBlock (store : Store WasmiStore) (amount : BitVec 32) :
    Result (Option (Store WasmiStore)) :=
  let counter := (unpackStore store).inner.fuel
  Aeneas.Std.bind (Fuel.consume_fuel counter ⟨amount.zeroExtend 64⟩) (fun (result, next) =>
    match result with
    | .Ok _ => .ok (some { store with fuel := ⟨next.remaining.bv, next.total.bv⟩ })
    | .Err _ => .ok none)

/-- The translated counter and the Wasmi call machine agree on block
admission and the exact counter that the typed trampoline receives. -/
theorem charge_block_matches (store : Store WasmiStore) (amount : BitVec 32) :
    chargeBlock store amount =
      .ok ((consumeBlock store.fuel amount).map fun fuel => { store with fuel }) := by
  let counter := (unpackStore store).inner.fuel
  let delta : U64 := ⟨amount.zeroExtend 64⟩
  have width : delta.val = amount.toNat := by
    change (amount.zeroExtend 64).toNat = amount.toNat
    have bounded := amount.isLt
    simp
    omega
  have checked := U64.checked_sub_bv_spec counter.remaining delta
  change Aeneas.Std.bind (Fuel.consume_fuel counter delta) _ = _
  rw [Fuel.consume_fuel]
  cases subtract : U64.checked_sub counter.remaining delta with
  | none =>
    rw [subtract] at checked
    have tooLarge : ¬ amount.toNat ≤ store.fuel.remaining.toNat := by
      change counter.remaining.val < delta.val at checked
      change ¬ amount.toNat ≤ counter.remaining.val
      omega
    simp [lift, bind_ok, consumeBlock, tooLarge, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | some remaining =>
    rw [subtract] at checked
    obtain ⟨enough, _, bits⟩ := checked
    have room : amount.toNat ≤ store.fuel.remaining.toNat := by
      change amount.toNat ≤ counter.remaining.val
      omega
    change remaining.bv = store.fuel.remaining - amount.zeroExtend 64 at bits
    simp [lift, bind_ok, consumeBlock, room, bits, core.option.Option.ok_or,
      core.result.Result.Insts.CoreOpsTry.branch]
    rfl

/-- Read the one live value at the admitted root Return, or forward the
tagged trap. A malformed root stack does not have a native export receipt. -/
def pendingOutcome : Outcome WasmiStore → Result CallResult
  | .resume state =>
    match state.callers, state.values.live with
    | [], [word] =>
      match (NativeWasmiExport.drainRoot ⟨word :: state.values.spare, 1⟩).1 with
      | [returned] => pendingCall (.ok returned)
      | _ => .fail .undef
    | _, _ => .fail .undef
  | .trapped tag _ _ _ =>
    match tag.payload with
    | .hostResult trap => pendingCall (.error trap)
    | .stackOverflow => .ok (.Err (.Wasm .StackOverflow))

/-- Settle the terminal store from the interpreter. The returned budget is
written to the Host it already contains, including on a rejected charge. -/
def settleStore (store : WasmiStore) (pending : CallResult) :
    Result (ExportResult × WasmiStore) :=
  let terminal := meteringState ⟨⟨store⟩, none⟩
  Aeneas.Std.bind (finish terminal pending) (fun (reply, next) =>
    .ok (reply, { next.caller.ctx.store with data := writeBudget store.data next.cell }))

/-- Final settlement publishes its exact budget in the original Host and
keeps the shared ledger, allocation identities, and reference counts. -/
theorem settle_store_writeback (store : WasmiStore) (pending : CallResult)
    (reply : ExportResult) (next : Metering.State NativeDispatchX2.SharedHost.StoreHost)
    (settled : finish (meteringState ⟨⟨store⟩, none⟩) pending = .ok (reply, next)) :
    ∃ final, settleStore store pending = .ok (reply, final) ∧
      final.inner = next.caller.ctx.store.inner ∧
      budgetCell final.data = next.cell ∧ ledgerCell final.data = ledgerCell store.data ∧
      NativeDispatchRc.hostLocations final.data = NativeDispatchRc.hostLocations store.data ∧
      final.data.strong = store.data.strong ∧
      final.data.payload.budget.strong = store.data.payload.budget.strong := by
  refine ⟨{ next.caller.ctx.store with data := writeBudget store.data next.cell },
    ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [settleStore, settled, bind_ok]

def finishOutcome (out : Outcome WasmiStore) : Result (ExportResult × WasmiStore) :=
  Aeneas.Std.bind (pendingOutcome out) (settleStore (unpackStore (outcomeStore out)))

def invokeFromCall (code : Array Instruction) (lookup : Lookup WasmiStore)
    (state : Active WasmiStore) (recursion maximum : Nat) : Result (ExportResult × WasmiStore) :=
  match callStep code lookup state recursion maximum with
  | some out => finishOutcome out
  | none => .fail .undef

def invokeFromBlock (code : Array Instruction) (lookup : Lookup WasmiStore)
    (state : Active WasmiStore) (amount : BitVec 32) (recursion maximum : Nat) :
    Result (ExportResult × WasmiStore) :=
  Aeneas.Std.bind (chargeBlock state.store amount) (fun charged =>
    match charged with
    | some store => invokeFromCall code lookup { state with store } recursion maximum
    | none => settleStore (unpackStore state.store) (.Err (.Wasm .OutOfFuel)))

/-- A rejected Wasmi block still reaches Soroban's final settlement with
the original interpreter store. The host callback is never entered. -/
theorem rejected_block_settles (code : Array Instruction) (lookup : Lookup WasmiStore)
    (state : Active WasmiStore) (amount : BitVec 32) (recursion maximum : Nat)
    (rejected : consumeBlock state.store.fuel amount = none) :
    invokeFromBlock code lookup state amount recursion maximum =
      settleStore (unpackStore state.store) (.Err (.Wasm .OutOfFuel)) := by
  rw [invokeFromBlock, charge_block_matches, rejected, bind_ok]; rfl

/-- An admitted block advances to the linked Call with the new counter. -/
theorem admitted_block_calls (code : Array Instruction) (lookup : Lookup WasmiStore)
    (state : Active WasmiStore) (amount : BitVec 32) (recursion maximum : Nat)
    (fuel : NativeWasmiHostCall.Fuel) (admitted : consumeBlock state.store.fuel amount = some fuel) :
    invokeFromBlock code lookup state amount recursion maximum =
      invokeFromCall code lookup { state with store := { state.store with fuel } } recursion maximum := by
  rw [invokeFromBlock, charge_block_matches, admitted, bind_ok]; rfl

/-- Starting at the linked Call in the admitted root frame, Wasmi either
returns the single word or carries the original host trap. Final settlement
uses exactly the Store returned by the checked shared-host dispatcher. -/
theorem linked_root_call_settles {Env : Type} (wire : Wire Env)
    (code : Array Instruction) (lookup : Lookup WasmiStore)
    (state : Active WasmiStore) (recursion maximum : Nat) (index : FuncIndex) (func tramp : Nat)
    (instances : Nat → WasmiInstance) (outside : Callback WasmiStore)
    (instruction : code[state.frame.ip]? = some (.call index))
    (resolved : lookup.getFunc state.frame.instanceId index = some func)
    (entity : lookup.resolveFunc func = some (.hostI64 tramp))
    (closure : lookup.trampoline tramp = some (trampoline instances wire outside))
    (bounded : state.frame.ip + 1 < code.size) (callRoom : state.callers.length ≠ recursion)
    (valueRoom : state.values.live.length + 1 ≤ maximum)
    (root : state.callers = []) (empty : state.values.live = [])
    (enabled : NativeWasmiFuel.Bridge.meteringEnabled (unpackStore state.store))
    (idle : (budgetCell (unpackStore state.store).data).borrowCount = 0)
    (live : 0 < (unpackStore state.store).data.strong)
    (room : (unpackStore state.store).data.strong + NativeDispatchRc.Pinned.cloneStep <
      2 ^ NativeDispatchRc.Pinned.pointerWidth) :
    let caller := callerView instances ⟨state.store, some state.frame.instanceId⟩
    ∃ reply final out,
      runShared caller wire = .ok (reply, final) ∧
      callStep code lookup state recursion maximum = some out ∧
      unpackStore (outcomeStore out) = final.ctx.store ∧
      pendingOutcome out = pendingCall reply ∧
      invokeFromCall code lookup state recursion maximum =
        Aeneas.Std.bind (pendingCall reply) (settleStore final.ctx.store) := by
  let entry : NativeWasmiHostCall.Caller WasmiStore := ⟨state.store, some state.frame.instanceId⟩
  obtain ⟨reply, final, ran, _, _⟩ :=
    WasmiCall.dispatch_receipt (callerView instances entry) wire none enabled idle live room
  have callback : trampoline instances wire outside entry =
      (reply.map (fun word => Int64.ofUInt64 (UInt64.ofBitVec word)), packStore final.ctx.store) := by
    unfold trampoline
    rw [ran, Result.match.ok]
  have called := NativeWasmiHostCall.linked_call code lookup state recursion maximum index func tramp
    (trampoline instances wire outside) instruction resolved entity closure bounded callRoom valueRoom
  dsimp only at called
  change trampoline instances wire outside ⟨state.store, some state.frame.instanceId⟩ = _ at callback
  rw [callback] at called
  cases observed : reply with
  | error trap =>
    rw [observed] at called
    refine ⟨.error trap, final, _, ?_, called, ?_, ?_, ?_⟩
    · exact observed ▸ ran
    · exact WasmiCall.unpack_pack_store _
    · rfl
    · rw [invokeFromCall, called]
      change Aeneas.Std.bind (pendingCall (.error trap)) (settleStore (unpackStore (packStore final.ctx.store))) = _
      rw [WasmiCall.unpack_pack_store]
  | ok word =>
    rw [observed] at called
    refine ⟨.ok word, final, _, ?_, called, ?_, ?_, ?_⟩
    · exact observed ▸ ran
    · exact WasmiCall.unpack_pack_store _
    · simp [pendingOutcome, root, empty, Except.map, NativeWasmiHostCall.encode_i64_word,
        NativeWasmiExport.drainRoot]
    · rw [invokeFromCall, called]
      simp [finishOutcome, pendingOutcome, root, empty, Except.map, outcomeStore,
        NativeWasmiHostCall.encode_i64_word, NativeWasmiExport.drainRoot, WasmiCall.unpack_pack_store]

end NativeDispatchX2.Invocation

#audit_soroban_theorem NativeDispatchX2.Invocation.charge_block_matches
#audit_soroban_theorem NativeDispatchX2.Invocation.rejected_block_settles
#audit_soroban_theorem NativeDispatchX2.Invocation.admitted_block_calls
#audit_soroban_theorem NativeDispatchX2.Invocation.linked_root_call_settles
#audit_soroban_theorem NativeDispatchX2.Invocation.settle_store_writeback
