import FromTables

namespace LedgerIntegration
open Aeneas Aeneas.Std srbl_abi srbl_host30.soroban_env_host.ledger_info
open SorobanLean.Host ChargeTrace LedgerRates

/-- Compose extracted ordinary debits, deadline and ABI conversion.
The boundary order and the mapping of missing deadlines to host errors
are supplied by this adapter. No successful outcome is presumed. -/
def execute (info : LedgerInfo) (fuel : UInt64) (p : Pair) :
    Result (Except HostError Value.Word × Pair) := do
  let (status, q) ← series p (boundary fuel)
  match status with
  | .error e => Result.ok (.error e, q)
  | .ok _ =>
    let deadline ← info.max_live_until_ledger_checked
    match deadline with
    | none => Result.ok (.error (.hostError 2 7), q)
    | some n =>
      let word ← pack_u32 n
      Result.ok (.ok word.bv, q)

theorem outcome (info : LedgerInfo) (ctx : LedgerContext.Info)
    (sequence : ctx.sequence = info.sequence_number.bv)
    (ttl : ctx.maxEntryTtl = info.max_entry_ttl.bv)
    (fuel : UInt64) (p : Pair) :
    ∃ answer q, execute info fuel p = .ok (answer, q) ∧
      LedgerImport.invoke ctx (rates p) fuel (view p) = (answer, view q) ∧
      rates q = rates p := by
  obtain ⟨status, q, ran, eq⟩ := many p (boundary fuel)
  rw [boundary_price] at eq
  have trace : Budget.run (view p) ((Meter.maxLiveUntil ctx).trace (rates p) fuel) =
      (status, view q) := eq
  have fixed := stable p q _ _ ran
  unfold execute LedgerImport.invoke Meter.Call.invoke
  rw [ran, bind_ok, trace]
  cases status with
  | error e => exact ⟨_, q, rfl, rfl, fixed⟩
  | ok u =>
    cases u
    simp only [Deadline.max_checked, bind_ok, Except.map, Meter.maxLiveUntil,
      LedgerContext.getMaxLiveUntilLedger, sequence, ttl]
    cases LedgerContext.checkedLiveUntilLedger info.sequence_number.bv info.max_entry_ttl.bv with
    | none => exact ⟨_, q, rfl, rfl, fixed⟩
    | some n =>
      simp only [Option.map_some, AbiCheck.packed_u, bind_ok]
      exact ⟨_, q, rfl, rfl, fixed⟩

end LedgerIntegration
#assert_module_standard_axioms
#emit_soroban_theorem_type LedgerIntegration.outcome
