import GuestOutcome

namespace LedgerIntegration
open Aeneas Aeneas.Std srbl_host30 srbl_host30.soroban_env_host.ledger_info
open SorobanLean.Host ChargeTrace LedgerRates HostCostProof HostBudgetProof

/-- Refill using the extracted remaining CPU and cost-model lookup. -/
def refill (p : Pair) : Result (Option UInt64) := do
  let left ← remaining p.1
  let model ← p.1.get_cost_model .WasmInsnExec
  match model with
  | .Err _ => Result.ok none
  | .Ok c => Result.ok (some (host left / max (host c.const_term) 1))

theorem refill_agrees (p : Pair) :
    refill p = .ok (some ((view p).fuelRemaining ((rates p) .WasmInsnExec).1.constant)) := by
  obtain ⟨c, found, read⟩ := lookup p.1 .WasmInsnExec
  unfold refill
  rw [remaining_refines, bind_ok, read, bind_ok]
  unfold rates request
  change _ = Result.ok (some ((view p).fuelRemaining
    (component (p.1.cost_models.to_slice.val[(index .WasmInsnExec).val]'(by
      have length : p.1.cost_models.to_slice.val.length = 95 := by simp
      rw [length]; exact index_lt _))).constant))
  rw [(List.getElem?_eq_some_iff.mp found).choose_spec]
  rfl

def finish (a : Answer) : Status → Answer
  | .error e => .error e
  | .ok _ => a

/-- The outer call settles fuel before propagating a trapped host error. -/
def settled (info : LedgerInfo) (first second tail : UInt64) (p : Pair) :
    Result (Answer × Pair) := do
  let (answer, q) ← guestRun info first second p
  let (status, r) ← series q [encode {cost := .WasmInsnExec, count := tail}]
  Result.ok (finish answer status, r)

def specification (ctx : LedgerContext.Info) (schedule : Meter.Schedule)
    (first second tail : UInt64) (initial : Budget.State) : Answer × Budget.State :=
  let (answer, q) := expected ctx schedule first second initial
  let (status, r) := Budget.run q [Meter.request schedule .WasmInsnExec none tail]
  (finish answer status, r)

theorem settled_agrees (info : LedgerInfo) (ctx : LedgerContext.Info)
    (seq : ctx.sequence = info.sequence_number.bv)
    (ttl : ctx.maxEntryTtl = info.max_entry_ttl.bv)
    (first second tail : UInt64) (p : Pair) :
    ∃ answer r, settled info first second tail p = .ok (answer, r) ∧
      specification ctx (rates p) first second tail (view p) = (answer, view r) ∧
      answer ≠ .ok none ∧ rates r = rates p := by
  obtain ⟨answer, q, ran, spec, valid, same⟩ := guest_agrees info ctx seq ttl first second p
  obtain ⟨status, r, paid, final⟩ := many q [encode {cost := .WasmInsnExec, count := tail}]
  have fixed := (stable q r _ _ paid).trans same
  simp only [List.map_cons, List.map_nil, price, priced, same] at final
  unfold settled specification
  rw [ran, bind_ok, spec]
  refine ⟨finish answer status, r, ?_, ?_, ?_, fixed⟩
  · change Aeneas.Std.bind (series q [encode {cost := .WasmInsnExec, count := tail}])
      (fun z => Result.ok (finish answer z.1, z.2)) = _
    rw [paid, bind_ok]
  · simp only [final]
  · cases status with
    | ok => exact valid
    | error => simp [finish]

end LedgerIntegration
#assert_module_standard_axioms
#emit_soroban_theorem_type LedgerIntegration.refill_agrees
#emit_soroban_theorem_type LedgerIntegration.settled_agrees
