import NativeDispatchX2.VmCall
import NativeDispatchX2.Prefix
import NativeDispatchX2.ArtifactBytes
import NativeLinkerX2

namespace NativeDispatchX2

open Aeneas Aeneas.Std
open SorobanLean Host Wasm
open NativeLinkerX2.Code.vm.func_info (native_x2_link_projection)

set_option maxRecDepth 8192

private def fixtureCore : Wasm.Module := {
  types := #[⟨#[], some .i64⟩]
  imports := #[⟨"x", "2", 0⟩]
  functions := #[⟨0, #[], [.call 0]⟩]
  exports := #[⟨"run", .func, 1⟩]
  custom := #[("contractenvmetav0", ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0])]
}

private theorem fixture_decoded : Binary.decode ArtifactBytes.bytes = .ok fixtureCore := by cbv
private theorem fixture_validated : Validate.validate fixtureCore = .ok () := by cbv
private theorem fixture_compatible : SorobanMeta.check fixtureCore 30 = .ok ⟨30, 0⟩ := by cbv

private theorem fixture_initialized : VM.instantiate fixtureCore = .ok {} := by cbv

attribute [local cbv_opaque] VM.run

private theorem run_fixture (costs : Budget.Schedule) (ledger : NativeLedgerContext.SharedBorrow.Cell)
    (fallback : VM.Host LedgerVmState) (initial : LedgerVmState) :
    VM.runExportOnInstance fixtureCore {} (ledgerVersionHost costs ledger fallback) initial "run" #[] 3 =
      let (reply, next) := (ImportDispatch.run (ImportDispatch.ledgerU32 costs (ledgerResult ledger)) #[]).run initial
      (reply.map (fun word => some (.i64 word)), next) := by
  let host := ledgerVersionHost costs ledger fallback
  let start : VM.State LedgerVmState := {
    frame := { result := some .i64, code := [.call 0] }
    callers := [{ result := some .i64 }]
    inst := {}
    host := initial
  }
  have started : VM.runExportOnInstance fixtureCore {} host initial "run" #[] 3 =
      (let (reply, final) := VM.run fixtureCore host {} 3 start; (reply, final.host)) := by
    cbv
  change VM.runExportOnInstance fixtureCore {} host initial "run" #[] 3 = _
  rw [started]
  have called := call_ledger_version fixtureCore {} start [] 0 ⟨"x", "2", 0⟩ costs ledger fallback
    (by decide) rfl rfl rfl
  rcases dispatched : (ImportDispatch.run (ImportDispatch.ledgerU32 costs (ledgerResult ledger)) #[]).run initial
    with ⟨reply, next⟩
  have step : VM.step fixtureCore host {} start = resumeLedgerCall start [] reply next := by
    simpa only [start, dispatched] using called
  rw [VM.run, step]
  cases reply with
  | error => rfl
  | ok word =>
    let after : VM.State LedgerVmState := {
      start with frame := { result := some .i64, stack := [.i64 word] }, host := next
    }
    let returned : VM.State LedgerVmState := { after with callers := [] }
    have inner : VM.step fixtureCore host {} after = .next returned := by
      simpa [after, returned, start, Wasm.Value.type] using
        VM.end_function_step fixtureCore host {} after rfl
    have outer : VM.step fixtureCore host {} returned = .done (.ok (some (.i64 word))) returned := by
      simpa [returned, after, start, Wasm.Value.type] using
        VM.end_function_step fixtureCore host {} returned rfl
    change (let (reply, final) := VM.run fixtureCore host {} 2 after; (reply, final.host)) = _
    rw [VM.run, inner]
    change (let (reply, final) := VM.run fixtureCore host {} 1 returned; (reply, final.host)) = _
    rw [VM.run, outer]
    rfl

def LinkAcceptsLedgerVersion (core : Wasm.Module) : Prop :=
  ∃ signature : FuncType, core.imports[0]? = some ⟨"x", "2", 0⟩ ∧ core.types[0]? = some signature ∧
    native_x2_link_projection 120#u8 50#u8 (if signature.params.isEmpty then 0#u32 else 1#u32)
      (if signature.result.isSome then 1#u32 else 0#u32) (signature.result == some .i64) = .ok 2#u8

/-- The exact fixture exports the metered ledger-version call. The initial
    production fuel and budget are the dispatcher-entry state, supplied
    independently of the proof evaluator's three-step bound. -/
def FixtureProperty (core : Wasm.Module) : Prop :=
  LinkAcceptsLedgerVersion core ∧ VM.instantiate core = .ok {} ∧
  ∀ {T Env : Type} (state : Metering.State T) (wire : Wire Env) (host : NativeLedgerContext.Code.host.Host)
    (ledger : NativeLedgerContext.SharedBorrow.Cell) (guest : Option LedgerContext.Info)
    (fallback : VM.Host LedgerVmState),
    NativeWasmiFuel.Bridge.meteringEnabled state.caller.ctx.store →
    state.cell.borrowCount = 0 →
    let initial := projectState state guest
    let costs := NativeBudget.Bridge.schedule state.cell.contents
    ∃ reply next,
      observeRun guest (run state wrapFuelError wire host ledger) = .ok (reply, next) ∧
      observeExtractedVersion state ledger guest = .ok (reply, next) ∧
      VM.runExportOnInstance core {} (ledgerVersionHost costs ledger fallback) initial "run" #[] 3 =
        (reply.map (fun word => some (.i64 word)), next)

theorem fixture_native_result :
    Artifact.Satisfies ArtifactBytes.bytes 30 FixtureProperty := by
  refine ⟨⟨fixtureCore, ⟨30, 0⟩, fixture_decoded, fixture_validated, fixture_compatible⟩, ?_, fixture_initialized, ?_⟩
  · exact ⟨⟨#[], some .i64⟩, rfl, rfl,
      (NativeLinkerX2.protocol_version_import_matches fixtureCore 0 ⟨#[], some .i64⟩ rfl).2⟩
  · intro T Env state wire host ledger guest fallback enabled idle
    have native := run_matches_modeled state wrapFuelError wire host ledger guest enabled idle
    have vm := run_fixture (NativeBudget.Bridge.schedule state.cell.contents) ledger fallback (projectState state guest)
    rcases dispatched : (ImportDispatch.run
      (ImportDispatch.ledgerU32 (NativeBudget.Bridge.schedule state.cell.contents) (ledgerResult ledger)) #[]).run
        (projectState state guest) with ⟨reply, next⟩
    have receipt := native.trans (congrArg Aeneas.Std.Result.ok dispatched)
    exact ⟨reply, next, receipt,
      (extracted_dispatcher_matches state wire host ledger guest enabled idle).trans receipt,
      by simpa only [dispatched] using vm⟩


/-- The pinned translator emits one ConsumeFuel for this function body:
block entry, the imported call, and the implicit return. -/
def fixtureBlockCharge : UInt64 := 69

def runFixtureFromBlock (core : Wasm.Module) (costs : Budget.Schedule)
    (ledger : NativeLedgerContext.SharedBorrow.Cell) (fallback : VM.Host LedgerVmState)
    (initial : LedgerVmState) : Except Trap (Option Wasm.Value) × LedgerVmState :=
  match Budget.consumeWasmiFuel initial.fuel fixtureBlockCharge with
  | (.error (), _) => (.error .outOfFuel, initial)
  | (.ok (), fuel) =>
    VM.runExportOnInstance core {} (ledgerVersionHost costs ledger fallback) { initial with fuel } "run" #[] 3

/-- Carry the exact fixture through the Wasmi block charge as well as
the dispatcher. A failing first block never runs the imported function. -/
theorem fixture_block_native_result :
    Artifact.Satisfies ArtifactBytes.bytes 30 (fun core =>
      ∀ {T Env : Type} (state : Metering.State T) (wire : Wire Env) (host : NativeLedgerContext.Code.host.Host)
        (ledger : NativeLedgerContext.SharedBorrow.Cell) (guest : Option LedgerContext.Info)
        (fallback : VM.Host LedgerVmState),
        NativeWasmiFuel.Bridge.meteringEnabled state.caller.ctx.store →
        state.cell.borrowCount = 0 →
        Aeneas.Std.bind (observeRun guest (runFromBlock state fixtureBlockCharge wire host ledger))
          (fun (reply, next) => .ok (reply.map (fun word => some (.i64 word : Wasm.Value)), next)) =
          .ok (runFixtureFromBlock core (NativeBudget.Bridge.schedule state.cell.contents)
            ledger fallback (projectState state guest))) := by
  refine ⟨⟨fixtureCore, ⟨30, 0⟩, fixture_decoded, fixture_validated, fixture_compatible⟩, ?_⟩
  intro T Env state wire host ledger guest fallback enabled idle
  rw [block_and_dispatch_matches state fixtureBlockCharge wire host ledger guest enabled idle, bind_ok]
  unfold modelFromBlock runFixtureFromBlock
  rcases charged : Budget.consumeWasmiFuel (projectState state guest).fuel fixtureBlockCharge with
    ⟨result, fuel⟩
  cases result with
  | error error => cases error; rfl
  | ok success =>
    cases success
    change _ = Result.ok (VM.runExportOnInstance fixtureCore {}
      (ledgerVersionHost (NativeBudget.Bridge.schedule state.cell.contents) ledger fallback)
      { projectState state guest with fuel } "run" #[] 3)
    rw [run_fixture]
    rfl

end NativeDispatchX2

#audit_soroban_artifact_theorem NativeDispatchX2.fixture_native_result for NativeDispatchX2.ArtifactBytes.bytes

#audit_soroban_artifact_theorem NativeDispatchX2.fixture_block_native_result for NativeDispatchX2.ArtifactBytes.bytes
