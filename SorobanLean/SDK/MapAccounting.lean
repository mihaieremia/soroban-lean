import SorobanLean.SDK.MapBuilder
import SorobanLean.SDK.MapOperations

/-! Independent finite-sum accounting for a sequence of typed assignments.
The reference tracks per-key amounts and never runs the map update operation. -/
namespace SorobanLean.SDK.StoredMap
open SorobanLean.Host
open CollectionAbi (Entries Ordered)

variable {κ α : Type} (schema : Schema κ α) (measure : RuntimeVal → Int)

def amounts (xs : Entries) (k : κ) : Map.Result Empty Int :=
  (Map.get cmp (Except.ok (ε := Unit)) xs (schema.key.encode k)).map
    (fun previous => (previous.map measure).getD 0)

variable [DecidableEq κ]

def netChange (view : κ → Map.Result Empty Int) : List (κ × α) → Map.Result Empty Int
  | [] => .ok 0
  | (key, value) :: tail => do
    let old ← view key
    let current := measure (schema.value.encode value)
    let rest ← netChange (fun q => if q = key then .ok current else view q) tail
    return current - old + rest

theorem populate_sum {m n : Entries} (pairs : List (κ × α)) (ord : Ordered m)
    (ok : populate schema m pairs = .ok n) :
    ∃ delta, netChange schema measure (amounts schema measure m) pairs = .ok delta ∧
      Map.sumBy measure n = Map.sumBy measure m + delta := by
  induction pairs generalizing m with
  | nil => cases ok; exact ⟨0, rfl, by simp⟩
  | cons p tail ih =>
    obtain ⟨k, x⟩ := p
    cases step : Map.set cmp m (schema.key.encode k) (schema.value.encode x) with
    | error e => simp [populate, step, Bind.bind, Except.bind] at ok
    | ok next =>
      simp only [populate, step, Bind.bind, Except.bind] at ok
      obtain ⟨prior, read, change⟩ := Map.sumBy_set measure step
      obtain ⟨rest, calcRest, sumRest⟩ := ih (Map.set_ordered Map.runtimeComparisonLaws step) ok
      have updated : amounts schema measure next = fun q =>
          if q = k then .ok (measure (schema.value.encode x)) else amounts schema measure m q := by
        funext q
        unfold amounts
        by_cases eq : q = k
        · subst q
          rw [Map.get_after_set_same Map.runtimeComparisonLaws step rfl]
          simp [Except.map]
        · rw [Map.get_after_set_other Map.runtimeComparisonLaws ord step
            (fun same => eq (schema.key.injective same)), ite_eq_right eq]
      have prev : amounts schema measure m k = .ok ((prior.map measure).getD 0) := by
        simp [amounts, read, Except.map]
      rw [updated] at calcRest
      refine ⟨measure (schema.value.encode x) - (prior.map measure).getD 0 + rest, ?_, by omega⟩
      simp only [netChange, prev, Bind.bind, Except.bind, calcRest, Pure.pure, Except.pure]

end SorobanLean.SDK.StoredMap
#assert_module_standard_axioms
