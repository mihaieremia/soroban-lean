import NativeDispatchX2.FixtureInvocation
import NativeDispatchX2.FinalSettlementModel
import NativeDispatchX2.SharedHostReady

namespace NativeDispatchX2.FixtureInvocationModel

open Aeneas.Std
open SorobanLean Host Budget
open SorobanLean.Wasm (Trap)
open NativeDispatchX2.FinalSettlement (CallResult ExportResult pendingCall)
open NativeDispatchX2.FinalSettlementModel (Reply modelFinish observeReply)
open NativeDispatchX2.Invocation (settleStore settle_store_writeback)
open NativeDispatchX2.SharedHost (budgetCell ledgerCell meteringState runShared)
open NativeDispatchX2.FixtureInvocation (expectedFixture invokeFixture)
open NativeDispatchX2.WasmiAddress (CodeMap StoreArenas)
open NativeDispatchX2.WasmiCall (WasmiInstance callerView packStore)
open NativeWasmiHostCall (Callback Word)
open SorobanLean.Wasm
open NativeDispatchX2.WasmiCall (WasmiStore unpackStore)
open NativeWasmiFuel.Bridge (budgetCounters meteringEnabled)
open NativeWasmiHostCall (Store consumeBlock)

def project {σ : Type} (guest : σ) (store : WasmiStore) : ImportDispatch.MeteredState σ :=
  projectState (meteringState ⟨⟨store⟩, none⟩) guest

def observe {σ : Type} (guest : σ) (run : Result (ExportResult × WasmiStore)) :
    Result (Reply × ImportDispatch.MeteredState σ) :=
  Aeneas.Std.bind run (fun (reply, store) => .ok (observeReply reply, project guest store))

/-- The enclosing export settles the same budget cell that the model
settles, and the modeled final state is projected after Host writeback. -/
theorem settle_store_matches_model {σ : Type} (store : WasmiStore) (pending : CallResult) (guest : σ)
    (enabled : meteringEnabled store) (idle : (budgetCell store.data).borrowCount = 0) :
    observe guest (settleStore store pending) = .ok
      (modelFinish (NativeBudget.Bridge.schedule (budgetCell store.data).contents) pending
        (project guest store)) := by
  let terminal := meteringState ⟨⟨store⟩, none⟩
  let expected := modelFinish (NativeBudget.Bridge.schedule terminal.cell.contents) pending
    (projectState terminal guest)
  obtain ⟨next, finished, projected, _, _⟩ :=
    FinalSettlementModel.finish_matches_settleWasmiFuel terminal pending guest enabled idle
  obtain ⟨final, settled, inner, cell, _, _, _, _⟩ :=
    settle_store_writeback store pending (FinalSettlementModel.encodeReply expected.1) next finished
  unfold observe
  rw [settled, bind_ok]
  have storeView : project guest final = projectState next guest := by
    change (⟨NativeBudget.Bridge.meter (budgetCell final.data).contents,
      budgetCounters final.inner.fuel, guest⟩ : ImportDispatch.MeteredState σ) = _
    rw [cell, inner]
    rfl
  have replyView : observeReply (FinalSettlementModel.encodeReply expected.1) = expected.1 := by
    cases expected.1 <;> rfl
  change Result.ok (observeReply (FinalSettlementModel.encodeReply expected.1), project guest final) = _
  rw [storeView, replyView, projected]
  rfl

/-- Wasmi's raw remainder and the projected Soroban consumed count encode
the same block admission, including the counters retained on rejection. -/
theorem block_matches_model (store : Store WasmiStore) (amount : BitVec 32) :
    let current := budgetCounters (unpackStore store).inner.fuel
    let delta : UInt64 := ⟨amount.zeroExtend 64⟩
    (match consumeBlock store.fuel amount with
      | none => (Except.error (), current)
      | some fuel => (Except.ok (), budgetCounters (unpackStore { store with fuel }).inner.fuel)) =
      consumeWasmiFuel current delta := by
  let current := budgetCounters (unpackStore store).inner.fuel
  let delta : UInt64 := ⟨amount.zeroExtend 64⟩
  have remaining : current.total - current.consumed = ⟨store.fuel.remaining⟩ := by
    apply UInt64.toBitVec_inj.mp
    change store.fuel.total - (store.fuel.total - store.fuel.remaining) = store.fuel.remaining
    rw [BitVec.sub_eq_add_neg, BitVec.neg_sub, ← BitVec.add_assoc]
    simp
  have deltaNat : delta.toNat = amount.toNat := by
    change (amount.zeroExtend 64).toNat = amount.toNat
    have bound := amount.isLt
    simp
    omega
  have comparison : delta ≤ (⟨store.fuel.remaining⟩ : UInt64) ↔ amount.toNat ≤ store.fuel.remaining.toNat := by
    rw [UInt64.le_iff_toNat_le, deltaNat]
    rfl
  change (match consumeBlock store.fuel amount with
    | none => (Except.error (), current)
    | some fuel => (Except.ok (), budgetCounters (unpackStore { store with fuel }).inner.fuel)) =
      consumeWasmiFuel current delta
  unfold consumeWasmiFuel
  rw [remaining]
  by_cases fits : amount.toNat ≤ store.fuel.remaining.toNat
  · simp only [consumeBlock, ite_eq_left fits, ite_eq_left (comparison.mpr fits)]
    have consumed : (⟨store.fuel.total - (store.fuel.remaining - amount.zeroExtend 64)⟩ : UInt64) =
        current.consumed + delta := by
      apply UInt64.toBitVec_inj.mp
      change store.fuel.total - (store.fuel.remaining - amount.zeroExtend 64) =
        (store.fuel.total - store.fuel.remaining) + amount.zeroExtend 64
      rw [BitVec.sub_eq_add_neg, BitVec.neg_sub, ← BitVec.add_assoc, ← BitVec.sub_eq_add_neg]
    exact congrArg (fun value => (Except.ok (), VmFuel.mk value current.total)) consumed
  · simp only [consumeBlock, ite_eq_right fits, ite_eq_right (mt comparison.mp fits)]

def modelPending : Except Trap (BitVec 64) → Result CallResult
  | .ok word => .ok (.Ok ⟨word⟩)
  | .error (.hostError kind code) => .ok (.Err (.Host (NativeWasmiExport.pack ⟨kind, code⟩)))
  | .error _ => .fail .undef

theorem pending_matches_model (reply : Except Trap (BitVec 64)) :
    pendingCall reply = modelPending reply := by
  cases reply with
  | ok word =>
    simp only [pendingCall, modelPending, NativeWasmiExport.dynamic_write_preserves_word, bind_ok]
    rfl
  | error trap => cases trap <;> rfl


/-- Model the fixture as one aggregate Wasmi charge, the admitted x/2
import, and Soroban's final settlement. Arena slots and Rust pointers do
not enter the result, meter, or fuel calculation. -/
def modelInvocation (initial : LedgerVmState) (costs : Schedule)
    (ledger : NativeLedgerContext.SharedBorrow.Cell) : Result (Reply × LedgerVmState) :=
  match consumeWasmiFuel initial.fuel fixtureBlockCharge with
  | (.error (), _) => .ok (modelFinish costs (.Err (.Wasm .OutOfFuel)) initial)
  | (.ok (), fuel) =>
    let (reply, terminal) := (ImportDispatch.run
      (ImportDispatch.ledgerU32 costs (ledgerResult ledger)) #[]).run { initial with fuel }
    Aeneas.Std.bind (modelPending reply) (fun pending => .ok (modelFinish costs pending terminal))


private theorem dispatch_has_pending (costs : Schedule) (ledger : NativeLedgerContext.SharedBorrow.Cell)
    (state : LedgerVmState) :
    ∃ pending, modelPending ((ImportDispatch.run
      (ImportDispatch.ledgerU32 costs (ledgerResult ledger)) #[]).run state).1 = .ok pending := by
  let hooks := ImportDispatch.ledgerU32 (σ := Option LedgerContext.Info) costs (ledgerResult ledger)
  rcases settled : bulkCharge costs state.meter .wasmInsnExec state.fuel.consumed none with ⟨status, meter⟩
  cases status with
  | error cause =>
    have rejected := settleWasmiFuel_failure costs state.meter state.fuel cause meter settled
    have call := ImportDispatch.run_settlement_trap costs hooks #[] state state state cause meter rfl rfl rejected
    change (ImportDispatch.run hooks #[]).run state = _ at call
    change ∃ pending, modelPending ((ImportDispatch.run hooks #[]).run state).1 = .ok pending
    rw [call]
    cases cause <;> exact ⟨_, rfl⟩
  | ok accepted =>
    cases accepted
    have settlement := settleWasmiFuel_success costs state.meter state.fuel meter settled
    rcases dispatched : bulkCharge costs meter .dispatchHostFunction 1 none with ⟨status, final⟩
    cases status with
    | error cause =>
      have call := ImportDispatch.run_dispatch_charge_trap costs hooks #[] state state state cause
        meter final rfl rfl settlement dispatched
      change (ImportDispatch.run hooks #[]).run state = _ at call
      change ∃ pending, modelPending ((ImportDispatch.run hooks #[]).run state).1 = .ok pending
      rw [call]
      cases cause <;> exact ⟨_, rfl⟩
    | ok accepted =>
      cases accepted
      rw [ImportDispatch.ledgerU32_charged costs (ledgerResult ledger) state meter final settlement dispatched]
      cases ledgerResult ledger with
      | ok word => exact ⟨_, rfl⟩
      | error cause => cases cause; exact ⟨_, rfl⟩

/-- The admitted fixture has a result even when Wasmi or the host traps.
The correspondence cannot hold merely by reducing both sides to a failed translation. -/
theorem model_invocation_returns (initial : LedgerVmState) (costs : Schedule)
    (ledger : NativeLedgerContext.SharedBorrow.Cell) :
    ∃ result, modelInvocation initial costs ledger = .ok result := by
  unfold modelInvocation
  rcases consumeWasmiFuel initial.fuel fixtureBlockCharge with ⟨status, fuel⟩
  cases status with
  | error cause => cases cause; exact ⟨_, rfl⟩
  | ok accepted =>
    cases accepted
    let entry : LedgerVmState := { initial with fuel }
    let dispatch := (ImportDispatch.run (ImportDispatch.ledgerU32 costs (ledgerResult ledger)) #[]).run entry
    obtain ⟨pending, found⟩ := dispatch_has_pending costs ledger entry
    change modelPending dispatch.1 = .ok pending at found
    change ∃ result, Aeneas.Std.bind (modelPending dispatch.1)
      (fun call => .ok (modelFinish costs call dispatch.2)) = .ok result
    rw [found, bind_ok]
    exact ⟨_, rfl⟩

/-- The linked Wasmi invocation agrees with the pure Lean model from the
first block charge to the encoded result and final Host meter and fuel.
The admitted import supplies its output store to settlement. -/
theorem fixture_matches_model {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap)
    (store : WasmiStore) (wire : Wire Env) (instances : Nat → WasmiInstance) (outside : Callback WasmiStore)
    (guest : Option LedgerContext.Info) (spare : List Word) (recursion maximum : Nat)
    (callRoom : 0 < recursion) (valueRoom : 1 ≤ maximum)
    (enabled : meteringEnabled store) (idle : (budgetCell store.data).borrowCount = 0)
    (live : 0 < store.data.strong)
    (room : store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2 ^ NativeDispatchRc.Pinned.pointerWidth) :
    observe guest (invokeFixture arena code store wire instances outside spare recursion maximum) =
      modelInvocation (project guest store) (NativeBudget.Bridge.schedule (budgetCell store.data).contents)
        (ledgerCell store.data) := by
  rw [FixtureInvocation.fixture_executes arena code store wire instances outside spare recursion maximum
    callRoom valueRoom enabled idle live room]
  let initial := packStore store
  let amount := fixtureBlockCharge.toBitVec.truncate 32
  have charge := block_matches_model initial amount
  have word : (⟨amount.zeroExtend 64⟩ : UInt64) = fixtureBlockCharge := by decide
  dsimp only at charge
  rw [WasmiCall.unpack_pack_store, word] at charge
  unfold expectedFixture modelInvocation
  change observe guest (match consumeBlock initial.fuel amount with
    | none => settleStore store (.Err (.Wasm .OutOfFuel))
    | some fuel => _) = _
  change _ = (match consumeWasmiFuel (budgetCounters store.inner.fuel) fixtureBlockCharge with
    | (.error (), _) => _
    | (.ok (), fuel) => _)
  rw [← charge]
  cases charged : consumeBlock initial.fuel amount with
  | none => exact settle_store_matches_model store (.Err (.Wasm .OutOfFuel)) guest enabled idle
  | some fuel =>
    let caller := callerView instances ⟨{ initial with fuel }, some arena.instances.size⟩
    have before :
        projectState (meteringState caller) guest =
          { project guest store with fuel := budgetCounters caller.ctx.store.inner.fuel } := rfl
    obtain ⟨reply, final, ran, modeled, _⟩ :=
      WasmiCall.dispatch_receipt caller wire guest enabled idle live room
    obtain ⟨finalEnabled, finalIdle, finalCosts⟩ :=
      SharedHostReady.runShared_ready caller wire reply final enabled idle live room ran
    rw [before] at modeled
    change observe guest (Aeneas.Std.bind (runShared caller wire) _) = _
    rw [ran, bind_ok]
    change observe guest (Aeneas.Std.bind (pendingCall reply) (settleStore final.ctx.store)) = _
    rw [pending_matches_model]
    let costs := NativeBudget.Bridge.schedule (budgetCell store.data).contents
    let entry : LedgerVmState := { project guest store with fuel := budgetCounters caller.ctx.store.inner.fuel }
    let modelCall : Except Trap (BitVec 64) × LedgerVmState :=
      (ImportDispatch.run (ImportDispatch.ledgerU32 costs (ledgerResult (ledgerCell store.data))) #[]).run entry
    have call : modelCall = (reply, projectState (meteringState final) guest) := modeled
    change _ = (let (out, terminal) := modelCall;
      Aeneas.Std.bind (modelPending out) (fun pending => .ok (modelFinish costs pending terminal)))
    rw [call]
    unfold observe
    rw [Aeneas.Std.bind_assoc]
    apply congrArg (Aeneas.Std.bind (modelPending reply))
    funext pending
    have settled := settle_store_matches_model final.ctx.store pending guest finalEnabled finalIdle
    dsimp only [observe] at settled
    rw [settled, finalCosts]
    rfl

/-- The exact Wasm artifact has the proved instantiation shape and the
full projected result, meter, and fuel of the modeled invocation. -/
theorem exact_fixture_model :
    Artifact.Satisfies ArtifactBytes.bytes 30 (fun core =>
      WasmiAddress.fixtureShape core ∧
      ∀ {Env : Type} (arena : StoreArenas WasmiStore) (code : CodeMap) (store : WasmiStore)
        (wire : Wire Env) (instances : Nat → WasmiInstance) (outside : Callback WasmiStore)
        (guest : Option LedgerContext.Info) (spare : List Word) (recursion maximum : Nat),
        0 < recursion → 1 ≤ maximum → meteringEnabled store → (budgetCell store.data).borrowCount = 0 →
        0 < store.data.strong →
        store.data.strong + NativeDispatchRc.Pinned.cloneStep < 2 ^ NativeDispatchRc.Pinned.pointerWidth →
        ∃ result,
          observe guest (invokeFixture arena code store wire instances outside spare recursion maximum) = .ok result ∧
          modelInvocation (project guest store) (NativeBudget.Bridge.schedule (budgetCell store.data).contents)
            (ledgerCell store.data) = .ok result) := by
  obtain ⟨loaded, shape⟩ := WasmiAddress.exact_fixture_shape
  refine ⟨loaded, shape, ?_⟩
  intro Env arena code store wire instances outside guest spare recursion maximum callRoom valueRoom
    enabled idle live room
  obtain ⟨result, modeled⟩ := model_invocation_returns (project guest store)
    (NativeBudget.Bridge.schedule (budgetCell store.data).contents) (ledgerCell store.data)
  exact ⟨result, (fixture_matches_model arena code store wire instances outside guest spare recursion maximum
    callRoom valueRoom enabled idle live room).trans modeled, modeled⟩

end NativeDispatchX2.FixtureInvocationModel

#audit_soroban_theorem NativeDispatchX2.FixtureInvocationModel.settle_store_matches_model
#audit_soroban_theorem NativeDispatchX2.FixtureInvocationModel.block_matches_model
#audit_soroban_theorem NativeDispatchX2.FixtureInvocationModel.pending_matches_model
#audit_soroban_theorem NativeDispatchX2.FixtureInvocationModel.model_invocation_returns
#audit_soroban_theorem NativeDispatchX2.FixtureInvocationModel.fixture_matches_model
#audit_soroban_artifact_theorem NativeDispatchX2.FixtureInvocationModel.exact_fixture_model for NativeDispatchX2.ArtifactBytes.bytes
