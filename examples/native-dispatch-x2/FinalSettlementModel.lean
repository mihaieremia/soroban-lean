import NativeDispatchX2.FinalSettlement

/-!
The final native export result and its complete budget transition agree with
`Budget.settleWasmiFuel` on an idle, metering-enabled terminal store.
To replay, run `scripts/test_native_x2_settlement_model.py` with the checked
dispatcher and export evidence directories.
-/

namespace NativeDispatchX2.FinalSettlementModel

open Aeneas.Std
open NativeBudget.Bridge (meter ofMeterResult schedule)
open NativeWasmiFuel.Bridge (meteringEnabled budgetCounters)
open NativeDispatchX2.FinalSettlement (CallResult ExportResult)
open NativeWasmiExport.Code.vm (proof_export_finish)
open SorobanLean.Host
open SorobanLean.Host.Budget

abbrev Word := BitVec 64
abbrev Reply := Except Word Word

/-- Preserve the encoded reply. In particular, an already boxed host error
keeps its original word even when its provenance is outside the VM model. -/
def observeReply : ExportResult → Reply
  | .Ok word => .ok word.bv
  | .Err word => .error word.bv

def encodeReply : Reply → ExportResult
  | .ok word => .Ok ⟨word⟩
  | .error word => .Err ⟨word⟩

private theorem observe_encoded (reply : Reply) : observeReply (encodeReply reply) = reply := by
  cases reply <;> rfl

def successReply : CallResult → Reply
  | .Ok word =>
    if ValueIntegrity.isGood word.bv then .ok word.bv else .error (GuestError.word ⟨8, 8⟩)
  | .Err (.Wasm code) => .error (GuestError.word (NativeWasmiExport.trapError code))
  | .Err (.Host word) | .Err (.Other word) => .error word.bv
  | .Err .Foreign => .error (GuestError.word ⟨1, 7⟩)

/-- The checked tail preserves the full export outcome after a successful
settlement, including the built-in trap mapping and original host word. -/
theorem export_reply_matches (pending : CallResult) :
    proof_export_finish (.Ok ()) pending = .ok (encodeReply (successReply pending)) := by
  cases pending with
  | Ok signed =>
    obtain ⟨word⟩ := signed
    change proof_export_finish (.Ok ()) (.Ok (NativeWasmiExport.wasmResult word)) = _
    rw [NativeWasmiExport.accepts_written_i64 word]
    simp only [successReply]
    split <;> rfl
  | Err cause =>
    cases cause with
    | Wasm code => exact NativeWasmiExport.forwards_builtin_trap code
    | Host word => cases word; exact NativeWasmiExport.forwards_host_trap _
    | Foreign => exact NativeWasmiExport.foreign_trap_becomes_internal_error
    | Other word => cases word; exact NativeWasmiExport.forwards_other_error _

def meterErrorWord : MeterError → Word
  | .internalError => GuestError.word ⟨7, 7⟩
  | .exceededLimit => GuestError.word ⟨7, 5⟩

theorem meter_error_word_matches (cause : MeterError) (error : NativeBudget.Code.host.error.HostError)
    (mapped : ofMeterResult (.error cause) = .Err error) :
    (FinalSettlement.settlementWord (Metering.wrapBudgetError error)).bv = meterErrorWord cause := by
  cases cause <;> cases mapped <;> rfl

def resolve (settled : Except MeterError Unit) (pending : CallResult) : Reply :=
  match settled with
  | .ok () => successReply pending
  | .error cause => .error (meterErrorWord cause)

theorem rejected_settlement_overrides (cause : MeterError) (pending : CallResult) :
    resolve (.error cause) pending = .error (meterErrorWord cause) := rfl

/-- The pure Lean operation on the complete meter, counter pair, and guest
projection. Only the settlement status controls whether the pending reply is read. -/
def modelFinish {σ : Type} (costs : Schedule) (pending : CallResult)
    (state : ImportDispatch.MeteredState σ) : Reply × ImportDispatch.MeteredState σ :=
  let (settled, meter, fuel) := settleWasmiFuel costs state.meter state.fuel
  (resolve settled pending, {state with meter, fuel})

/-- A terminal caller with metering enabled and an idle budget cell settles to
the same full meter, fuel, and encoded export reply as the pure Lean operation.
The native schedule and idle borrow status are also preserved. -/
theorem finish_matches_settleWasmiFuel {T σ : Type} (terminal : Metering.State T) (pending : CallResult)
    (guest : σ) (enabled : meteringEnabled terminal.caller.ctx.store) (idle : terminal.cell.borrowCount = 0) :
    let costs := schedule terminal.cell.contents
    let expected := modelFinish costs pending (projectState terminal guest)
    ∃ next, FinalSettlement.finish terminal pending = .ok (encodeReply expected.1, next) ∧
      projectState next guest = expected.2 ∧ schedule next.cell.contents = costs ∧ next.cell.borrowCount = 0 := by
  obtain ⟨receiptStatus, receiptMeter, receiptSchedule, released⟩ := settlementCharge_matches terminal idle
  rcases charged : settlementCharge terminal with ⟨status, updatedMeter⟩
  have chargedModel : bulkCharge (schedule terminal.cell.contents) (projectState terminal guest).meter
      .wasmInsnExec (projectState terminal guest).fuel.consumed none = (status, updatedMeter) := charged
  have finalMeter : meter (Metering.settlementReceipt terminal).cell.contents = updatedMeter := by
    rw [receiptMeter, charged]
  cases status with
  | ok success =>
    cases success
    have accepted : (Metering.settlementReceipt terminal).result = .Ok () := by
      rw [receiptStatus, charged]
      rfl
    have settled := settleWasmiFuel_success _ _ _ _ chargedModel
    refine ⟨FinalSettlement.afterSuccess terminal, ?_, ?_, receiptSchedule, released⟩
    · rw [FinalSettlement.finish_charge_success terminal pending enabled accepted,
        export_reply_matches, bind_ok]
      simp [modelFinish, settled, resolve]
    · simp only [modelFinish, settled]
      change projectState (FinalSettlement.afterSuccess terminal) guest = ⟨updatedMeter, {}, guest⟩
      change (⟨meter (Metering.settlementReceipt terminal).cell.contents,
        budgetCounters (Metering.resetCaller terminal.caller).ctx.store.inner.fuel, guest⟩ :
        ImportDispatch.MeteredState σ) = _
      rw [finalMeter, (Metering.resetCaller_effects terminal.caller).1]
  | error cause =>
    obtain ⟨error, rejected⟩ : ∃ error, (Metering.settlementReceipt terminal).result = .Err error := by
      rw [receiptStatus, charged]
      cases cause <;> exact ⟨_, rfl⟩
    have mapped : ofMeterResult (.error cause) = .Err error := by
      rw [← rejected, receiptStatus, charged]
    have word := meter_error_word_matches cause error mapped
    have settled := settleWasmiFuel_failure _ _ _ _ _ chargedModel
    let next := {terminal with cell := (Metering.settlementReceipt terminal).cell}
    refine ⟨next, ?_, ?_, receiptSchedule, released⟩
    · rw [FinalSettlement.finish_charge_failure terminal pending enabled error rejected]
      simp only [modelFinish, settled, resolve, encodeReply]
      have wordEq : FinalSettlement.settlementWord (Metering.wrapBudgetError error) = ⟨meterErrorWord cause⟩ := by
        exact (UScalar.eq_equiv_bv_eq _ _).mpr word
      rw [wordEq]
    · simp only [modelFinish, settled]
      change (⟨meter (Metering.settlementReceipt terminal).cell.contents,
        (projectState terminal guest).fuel, guest⟩ : ImportDispatch.MeteredState σ) =
          ⟨updatedMeter, (projectState terminal guest).fuel, guest⟩
      rw [finalMeter]

def observeFinish {T σ : Type} (guest : σ) (finished : Result (ExportResult × Metering.State T)) :
    Result (Reply × ImportDispatch.MeteredState σ) := do
  let (reply, next) ← finished
  .ok (observeReply reply, projectState next guest)

theorem observe_finish_matches {T σ : Type} (terminal : Metering.State T) (pending : CallResult)
    (guest : σ) (enabled : meteringEnabled terminal.caller.ctx.store) (idle : terminal.cell.borrowCount = 0) :
    observeFinish guest (FinalSettlement.finish terminal pending) =
      .ok (modelFinish (schedule terminal.cell.contents) pending (projectState terminal guest)) := by
  obtain ⟨next, finished, projected, _, _⟩ := finish_matches_settleWasmiFuel terminal pending guest enabled idle
  rw [observeFinish, finished, bind_ok]
  change Result.ok (observeReply (encodeReply _), projectState next guest) = _
  rw [observe_encoded, projected]

end NativeDispatchX2.FinalSettlementModel

#audit_soroban_theorem NativeDispatchX2.FinalSettlementModel.export_reply_matches
#audit_soroban_theorem NativeDispatchX2.FinalSettlementModel.meter_error_word_matches
#audit_soroban_theorem NativeDispatchX2.FinalSettlementModel.rejected_settlement_overrides
#audit_soroban_theorem NativeDispatchX2.FinalSettlementModel.finish_matches_settleWasmiFuel
#audit_soroban_theorem NativeDispatchX2.FinalSettlementModel.observe_finish_matches
