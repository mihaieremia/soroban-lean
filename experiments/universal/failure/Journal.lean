import EventProjection

namespace Failure.Journal
open SorobanLean.Host.Events

variable {α : Type}

theorem payloads (xs : List (α × Bool)) (mark : Nat) :
    (rollback mark xs).map Prod.fst = xs.map Prod.fst := by
  induction xs generalizing mark with
  | nil => rfl
  | cons x xs ih =>
    cases mark <;> simp [rollback, execute, show ∀ n, (execute false n xs).map Prod.fst =
      xs.map Prod.fst from ih]

theorem suffix (prior recent : List (α × Bool)) :
    rollback prior.length (prior ++ recent) = prior ++ recent.map (fun x => (x.1, false)) := by
  induction prior with
  | nil =>
    induction recent with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons (x.1, false)) ih
  | cons x xs ih => exact congrArg (List.cons x) ih

theorem nested (xs : List (α × Bool)) (a b : Nat) :
    rollback b (rollback a xs) = rollback (min a b) xs := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    cases a <;> cases b <;> simp [rollback, execute, Nat.succ_min_succ,
      show ∀ a b, execute false b (execute false a xs) = execute false (min a b) xs from ih]

def entry (e : ContractEvent) := ({ e with inSuccessfulCall := true }, e.inSuccessfulCall)

private theorem projected (xs : List ContractEvent) (mark offset : Nat) :
    rollback (mark - offset) (xs.map entry) =
      ((xs.zipIdx offset).map fun (e, i) =>
        if i < mark then e else { e with inSuccessfulCall := false }).map entry := by
  induction xs generalizing offset with
  | nil => rfl
  | cons x xs ih =>
    have step := ih (offset+1)
    by_cases h : offset < mark
    · rw [show mark - offset = mark - (offset + 1) + 1 by omega]
      simp only [List.map_cons, rollback, execute, List.zipIdx, ite_eq_left h]
      exact congrArg (List.cons (entry x)) step
    · rw [show mark - offset = 0 by omega]
      rw [show mark - (offset+1) = 0 by omega] at step
      simp only [List.map_cons, rollback, execute, List.zipIdx, ite_eq_right h]
      exact congrArg (List.cons ((entry x).1, false)) step

theorem corresponds (xs : Buffer) (mark : Nat) :
    rollback mark (xs.toList.map entry) = (Buffer.rollback xs mark).toList.map entry := by
  exact projected xs.toList mark 0

end Failure.Journal
#assert_module_standard_axioms
#emit_soroban_theorem_type Failure.Journal.payloads
#emit_soroban_theorem_type Failure.Journal.suffix
#emit_soroban_theorem_type Failure.Journal.nested
#emit_soroban_theorem_type Failure.Journal.corresponds
