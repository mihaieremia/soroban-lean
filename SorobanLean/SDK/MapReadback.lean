import SorobanLean.SDK.MapBuilder

/-! Ordered map mutations only decode the selected record, if needed. -/
namespace SorobanLean.SDK.StoredMap
open SorobanLean.Host
open CollectionAbi (Entries Ordered)

variable {κ α : Type} (schema : Schema κ α) {m n : Entries}

/-- Unwritten keys retain their exact lookup outcome for every decoder, including
the identity decoder on raw values and decoders that can panic on conversion. -/
theorem populate_frame (pairs : List (κ × α)) (ord : Ordered m)
    (ok : populate schema m pairs = .ok n) (q : RuntimeVal)
    (outside : ∀ p ∈ pairs, q ≠ schema.key.encode p.1)
    (decode : RuntimeVal → Except δ β) :
    Map.get cmp decode n q = Map.get cmp decode m q := by
  induction pairs generalizing m with
  | nil => cases ok; rfl
  | cons p tail ih =>
    obtain ⟨k, x⟩ := p
    cases step : Map.set cmp m (schema.key.encode k) (schema.value.encode x) with
    | error e => simp [populate, step, Bind.bind, Except.bind] at ok
    | ok next =>
      simp only [populate, step, Bind.bind, Except.bind] at ok
      rw [ih (Map.set_ordered Map.runtimeComparisonLaws step) ok
        (fun p mem => outside p (List.mem_cons_of_mem _ mem))]
      exact Map.get_after_set_other Map.runtimeComparisonLaws ord step (outside (k, x) (by simp))

variable [DecidableEq κ]

def lookupAfter (q : κ) (pairs : List (κ × α)) (prior : Map.Result Empty (Option α)) :=
  pairs.foldl (fun old p => if q = p.1 then .ok (some p.2) else old) prior

theorem populate_lookup (pairs : List (κ × α)) (ord : Ordered m)
    (ok : populate schema m pairs = .ok n) (q : κ) :
    Map.get cmp schema.value.decode n (schema.key.encode q) =
      lookupAfter q pairs (Map.get cmp schema.value.decode m (schema.key.encode q)) := by
  induction pairs generalizing m with
  | nil => cases ok; rfl
  | cons p tail ih =>
    obtain ⟨k, x⟩ := p
    cases step : Map.set cmp m (schema.key.encode k) (schema.value.encode x) with
    | error e => simp [populate, step, Bind.bind, Except.bind] at ok
    | ok next =>
      simp only [populate, step, Bind.bind, Except.bind] at ok
      rw [ih (Map.set_ordered Map.runtimeComparisonLaws step) ok]
      by_cases same : q = k
      · subst q
        rw [Map.get_after_set_same Map.runtimeComparisonLaws step (schema.value.roundtrip x)]
        simp [lookupAfter]
      · rw [Map.get_after_set_other Map.runtimeComparisonLaws ord step
          (fun eq => same (schema.key.injective eq))]
        simp [lookupAfter, same]

end SorobanLean.SDK.StoredMap
#assert_module_standard_axioms
