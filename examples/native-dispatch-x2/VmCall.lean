import NativeDispatchX2.Dispatcher

namespace NativeDispatchX2

open Aeneas.Std (Result)
open SorobanLean Host Wasm

abbrev LedgerVmState := ImportDispatch.MeteredState (Option LedgerContext.Info)

/-- Install the metered ledger-version path alongside the other host imports. -/
def ledgerVersionHost (costs : Budget.Schedule) (ledger : NativeLedgerContext.SharedBorrow.Cell)
    (fallback : VM.Host LedgerVmState) : VM.Host LedgerVmState := fun imported args memory state =>
  if GuestContext.operation imported = some .ledgerVersion then
    if args.isEmpty then
      let (result, next) := (ImportDispatch.run (ImportDispatch.ledgerU32 costs (ledgerResult ledger)) #[]).run state
      { result := result.map (fun word => some (.i64 word)), memory, state := next }
    else
      { result := .error .typeMismatch, memory, state }
  else
    fallback imported args memory state

def resumeLedgerCall (state : VM.State LedgerVmState) (rest : List Instr)
    (reply : Except Trap (BitVec 64)) (next : LedgerVmState) : VM.Step LedgerVmState :=
  let updated := { state with host := next, frame := { state.frame with code := rest } }
  match reply with
  | .error trap => .done (.error trap) updated
  | .ok word => .next { updated with frame := { updated.frame with stack := .i64 word :: state.frame.stack } }

/-- Calling a validated nullary i64 import consumes no Wasm operands and
    changes neither memory nor the caller stack on a host trap. -/
theorem call_ledger_version (m : Module) (limits : VM.LimitsConfig)
    (state : VM.State LedgerVmState) (rest : List Instr) (index : Nat)
    (imported : Import) (costs : Budget.Schedule) (ledger : NativeLedgerContext.SharedBorrow.Cell)
    (fallback : VM.Host LedgerVmState) (isImport : index < m.imports.size)
    (foundImport : m.imports[index]? = some imported)
    (foundType : VM.functionType m index = .ok ⟨#[], some .i64⟩)
    (selected : GuestContext.operation imported = some .ledgerVersion) :
    let before := { state with frame := { state.frame with code := .call index :: rest } }
    let (result, next) := (ImportDispatch.run (ImportDispatch.ledgerU32 costs (ledgerResult ledger)) #[]).run state.host
    VM.step m (ledgerVersionHost costs ledger fallback) limits before =
      resumeLedgerCall state rest result next := by
  dsimp only
  rcases dispatched : (ImportDispatch.run (ImportDispatch.ledgerU32 costs (ledgerResult ledger)) #[]).run state.host
    with ⟨reply, next⟩
  rw [VM.call_import_step m _ limits state rest index _ imported isImport foundImport foundType]
  cases reply <;> simp [ledgerVersionHost, selected, dispatched, resumeLedgerCall, Except.map, Wasm.Value.type]

/-- The native receipts and the VM call step agree on the host result and
    updated meter. The Wasmi fuel at host entry is supplied by the caller. -/
theorem native_ledger_version_call {T Env : Type} (native : Metering.State T) (wire : Wire Env)
    (host : NativeLedgerContext.Code.host.Host) (ledger : NativeLedgerContext.SharedBorrow.Cell)
    (m : Module) (limits : VM.LimitsConfig) (state : VM.State LedgerVmState) (rest : List Instr)
    (index : Nat) (imported : Import) (fallback : VM.Host LedgerVmState)
    (enabled : NativeWasmiFuel.Bridge.meteringEnabled native.caller.ctx.store)
    (idle : native.cell.borrowCount = 0) (projected : state.host = projectState native state.host.guest)
    (isImport : index < m.imports.size) (foundImport : m.imports[index]? = some imported)
    (foundType : VM.functionType m index = .ok ⟨#[], some .i64⟩)
    (selected : GuestContext.operation imported = some .ledgerVersion) :
    let costs := NativeBudget.Bridge.schedule native.cell.contents
    let before := { state with frame := { state.frame with code := .call index :: rest } }
    ∃ result next,
      observeRun state.host.guest (run native wrapFuelError wire host ledger) = .ok (result, next) ∧
      VM.step m (ledgerVersionHost costs ledger fallback) limits before =
        resumeLedgerCall state rest result next := by
  let costs := NativeBudget.Bridge.schedule native.cell.contents
  have nativeRun := run_matches_modeled native wrapFuelError wire host ledger state.host.guest enabled idle
  rw [← projected] at nativeRun
  have vm := call_ledger_version m limits state rest index imported costs ledger fallback
    isImport foundImport foundType selected
  rcases dispatched : (ImportDispatch.run (ImportDispatch.ledgerU32 costs (ledgerResult ledger)) #[]).run state.host
    with ⟨reply, next⟩
  refine ⟨reply, next, ?_, ?_⟩
  · simpa only [costs, dispatched] using nativeRun
  · simpa only [dispatched] using vm

end NativeDispatchX2

#audit_soroban_theorem NativeDispatchX2.call_ledger_version
#audit_soroban_theorem NativeDispatchX2.native_ledger_version_call
