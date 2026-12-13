import SorobanLean.Host.Meter

/-!
Composing decoded metered calls with no intervening refunds. Each call may
use a different fuel amount. The flattened trace preserves failure state,
including the debit that exhausted the budget. The schedule and traces are
supplied by the caller. Their correspondence to production remains open.
-/
namespace SorobanLean.Host.Meter.Batch
open Budget

variable {α : Type}

abbrev Item (α : Type) := Call α × UInt64

def trace (rates : Schedule) (xs : List (Item α)) : List Request :=
  xs.flatMap fun x => x.1.trace rates x.2

def values (xs : List (Item α)) : List α := xs.map fun x => x.1.eval ()

def invoke (rates : Schedule) (s : State) : List (Item α) → Except HostError (List α) × State
  | [] => (.ok [], s)
  | (op, fuel) :: rest =>
    match op.invoke rates fuel s with
    | (.error e, next) => (.error e, next)
    | (.ok a, next) =>
      let (out, last) := invoke rates next rest
      (out.map (a :: ·), last)

theorem run_append (s : State) (xs ys : List Request) :
    Budget.run s (xs ++ ys) =
      match Budget.run s xs with
      | (.error e, failed) => (.error e, failed)
      | (.ok (), next) => Budget.run next ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, Budget.run, Budget.run]
    cases charge s x with
    | mk r next => cases r <;> simp [ih]

theorem flatten (rates : Schedule) (s : State) (xs : List (Item α)) :
    invoke rates s xs =
      let (out, last) := Budget.run s (trace rates xs)
      (out.map (fun _ => values xs), last) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨op, fuel⟩ := x
    have eq : trace rates ((op, fuel) :: xs) = op.trace rates fuel ++ trace rates xs := rfl
    rw [invoke, eq, run_append, Call.invoke]
    cases Budget.run s (op.trace rates fuel) with
    | mk r next =>
      cases r with
      | error => rfl
      | ok =>
        simp only [Except.map, ih next]
        cases Budget.run next (trace rates xs) with
        | mk out final => cases out <;> rfl

theorem success_iff (rates : Schedule) (s : State) (xs : List (Item α)) (result : List α) :
    (invoke rates s xs).1 = .ok result ↔
      (xs = [] ∨ Fits s (trace rates xs)) ∧ values xs = result := by
  rw [flatten]
  by_cases empty : xs = []
  · subst xs
    simp [trace, Budget.run, Except.map]
  · have ne : trace rates xs ≠ [] := by
      cases xs with
      | nil => contradiction
      | cons => simp [trace, Call.trace]
    rw [or_iff_right empty, ← run_iff s _ ne]
    cases Budget.run s (trace rates xs) with
    | mk out final => cases out <;> simp [Except.map]

theorem final_usage {s : State} {rs : List Request}
    (ok : (Budget.run s rs).1 = .ok ()) :
    let t := (Budget.run s rs).2
    t.cpu.net.toNat = min (s.cpu.net.toNat + cpuTotal rs) ceiling ∧
    t.memory.net.toNat = min (s.memory.net.toNat + memoryTotal rs) ceiling := by
  induction rs generalizing s with
  | nil =>
    simp only [Budget.run, cpuTotal, memoryTotal, List.map_nil, List.sum_nil, Nat.add_zero, ceiling]
    have := s.cpu.net.toNat_lt
    have hm := s.memory.net.toNat_lt
    omega
  | cons r rs ih =>
    obtain ⟨shape,cpu,mem,_⟩ := (fits_cons s r rs).mp ((run_iff s _ (by simp)).mp ok)
    rw [Budget.run, (Budget.success_iff s r).mpr ⟨shape,cpu,mem⟩] at ok ⊢
    have step := ih (s := after s r) ok
    change (Budget.run (after s r) rs).2.cpu.net.toNat = _ ∧
      (Budget.run (after s r) rs).2.memory.net.toNat = _
    rw [step.1, step.2]
    simp only [after, Request.cpuAfter, Request.memoryAfter, Dimension.add, saturate_spec,
      cpuTotal, memoryTotal, List.map_cons, List.sum_cons]
    omega

end SorobanLean.Host.Meter.Batch
#assert_module_standard_axioms
