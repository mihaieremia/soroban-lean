import Prepaid

/-! Ordinary (non-shadow) metering in host 30.0.1. A supplied trace may
interleave charges and releases of VM memory. Each refund lowers the net
memory count with saturation at zero. The first charge failure retains the
failing state and stops this trace. Any later cleanup forms a new trace.
Tracker availability and the choice of actions remain caller assumptions. -/
namespace LedgerActions
open Aeneas Aeneas.Std SorobanLean.Host HostCostProof ChargeTrace LedgerRates

inductive Action where
  | charge (e : LedgerRates.Event)
  | refund (amount : UInt64)

def advance (rates : Meter.Schedule) (s : Budget.State) : Action → Budget.Outcome
  | .charge e => Budget.charge s (Meter.request rates e.cost e.input e.count)
  | .refund amount => (.ok (), s.refund amount)

def run (rates : Meter.Schedule) (s : Budget.State) : List Action → Budget.Outcome
  | [] => (.ok (), s)
  | x :: xs =>
    match advance rates s x with
    | (.error e, q) => (.error e, q)
    | (.ok _, q) => run rates q xs

def extractedStep (p : Pair) : Action → Result (Status × Pair)
  | .charge e => step p (encode e)
  | .refund amount => do
    let d ← srbl_host30.refund p.2 (scalar amount)
    Result.ok (.ok (), p.1, d)

def series (p : Pair) : List Action → Result (Status × Pair)
  | [] => .ok (.ok (), p)
  | x :: xs => do
    let response ← extractedStep p x
    match response.1 with
    | .error _ => Result.ok response
    | .ok _ => series response.2 xs

theorem single (p : Pair) (x : Action) :
    ∃ status q, extractedStep p x = .ok (status, q) ∧
      advance (rates p) (view p) x = (status, view q) ∧ rates q = rates p := by
  cases x with
  | charge e =>
    obtain ⟨status, q, ran, eq, fixed⟩ := one p (encode e)
    rw [price] at eq
    exact ⟨status, q, ran, eq, by unfold rates; rw [funext fixed]⟩
  | refund amount =>
    simp only [extractedStep, srbl_host30.refund, srbl_host30.dimension.BudgetDimension.refund,
      core.num.U64.saturating_sub, UScalar.saturating_sub, Nat.zero_max, lift, bind_ok]
    exact ⟨_, _, rfl, rfl, rfl⟩

/-- All trace lengths and outcomes. The projection preserves limits, net
counts and peaks of both dimensions, and the initial cost schedule applies
throughout even with repeated or oversized refunds. -/
theorem sequence (p : Pair) (xs : List Action) :
    ∃ status q, series p xs = .ok (status, q) ∧
      run (rates p) (view p) xs = (status, view q) ∧ rates q = rates p := by
  induction xs generalizing p with
  | nil => exact ⟨.ok (), p, rfl, rfl, rfl⟩
  | cons x xs ih =>
    obtain ⟨status, mid, step_ok, eq, fixed⟩ := single p x
    rw [series, step_ok, bind_ok, run, eq]
    cases status with
    | error err => exact ⟨.error err, mid, rfl, rfl, fixed⟩
    | ok u =>
      obtain ⟨answer, q, ran, same, stable⟩ := ih mid
      rw [fixed] at same
      exact ⟨answer, q, ran, same, stable.trans fixed⟩

private theorem advance_peak (schedule : Meter.Schedule) (s : Budget.State) (x : Action) :
    let q := (advance schedule s x).2
    s.cpu.peak ≤ q.cpu.peak ∧ s.memory.peak ≤ q.memory.peak := by
  cases x with
  | refund => exact ⟨UInt64.le_refl _, UInt64.le_refl _⟩
  | charge e =>
    let r := Meter.request schedule e.cost e.input e.count
    have hc : s.cpu.peak ≤ (r.cpuAfter s).peak := (Budget.peak_bounds _ _).1
    have hm : s.memory.peak ≤ (r.memoryAfter s).peak := (Budget.peak_bounds _ _).1
    simp only [advance, Budget.charge]
    repeat' split
    all_goals first
      | exact ⟨hc, hm⟩
      | exact ⟨hc, UInt64.le_refl _⟩
      | exact ⟨UInt64.le_refl _, UInt64.le_refl _⟩

/-- Neither a refund nor a failure can lower the peak used for provisioning. -/
theorem peak_monotone (schedule : Meter.Schedule) (s : Budget.State) (xs : List Action) :
    let q := (run schedule s xs).2
    s.cpu.peak ≤ q.cpu.peak ∧ s.memory.peak ≤ q.memory.peak := by
  induction xs generalizing s with
  | nil => exact ⟨UInt64.le_refl _, UInt64.le_refl _⟩
  | cons x xs ih =>
    have h := advance_peak schedule s x
    rw [run]
    cases eq : advance schedule s x with
    | mk status q =>
      rw [eq] at h
      cases status with
      | error => exact h
      | ok =>
        exact ⟨UInt64.le_trans h.1 (ih q).1, UInt64.le_trans h.2 (ih q).2⟩

end LedgerActions
#assert_module_standard_axioms
#emit_soroban_theorem_type LedgerActions.single
#emit_soroban_theorem_type LedgerActions.sequence
#emit_soroban_theorem_type LedgerActions.peak_monotone
