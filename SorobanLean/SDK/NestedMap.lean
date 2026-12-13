import SorobanLean.SDK.MapLaws
import SorobanLean.ProofAudit

/-!
Two-level maps over decoded RuntimeVal keys. A missing row denotes an empty
inner map. A row of the wrong type propagates a conversion panic. An update
returns the new outer map only after both SDK writes have succeeded.
-/
namespace SorobanLean.SDK.NestedMap

open SorobanLean.Host
open CollectionAbi (Entries Ordered)

abbrev compareKey := CollectionAbi.cmp (ε := Empty)

def row (m : Entries) (i : RuntimeVal) : Map.Result Empty Entries :=
  (Map.get compareKey Map.try_from_val m i).map (·.getD [])

def get (decode : RuntimeVal → Except δ α) (m : Entries) (i j : RuntimeVal) :
    Map.Result Empty (Option α) := do
  Map.get compareKey decode (← row m i) j

def set (m : Entries) (i j v : RuntimeVal) : Map.Result Empty Entries := do
  let next ← Map.set compareKey (← row m i) j v
  Map.set compareKey m i (.map next)

/-- Rows that decode successfully must be ordered. The frame theorems
preserve conversion failures for queries of other rows. -/
def OrderedRows (m : Entries) : Prop :=
  ∀ i r, row m i = .ok r → Ordered r

variable {m t : Entries} {i j v q k : RuntimeVal}
  {decode : RuntimeVal → Except δ α} {x : α}

theorem set_spec : set m i j v = .ok t ↔
    ∃ a b, row m i = .ok a ∧ Map.set compareKey a j v = .ok b ∧
      Map.set compareKey m i (.map b) = .ok t := by
  unfold set
  cases h : row m i with
  | error e => simp [Bind.bind, Except.bind]
  | ok r =>
    cases h' : Map.set compareKey r j v <;> simp [Bind.bind, Except.bind, h']

theorem row_written {r} (h : Map.set compareKey m i (.map r) = .ok t) :
    row t i = .ok r := by
  have decoded : Map.try_from_val (.map r) = .ok r := rfl
  rw [row, Map.get_after_set_same Map.runtimeComparisonLaws h decoded]
  rfl

theorem row_frame (order : Ordered m) (write : set m i j v = .ok t) (diff : q ≠ i) :
    row t q = row m q := by
  obtain ⟨_, _, _, _, outer⟩ := set_spec.mp write
  rw [row, row, Map.get_after_set_other Map.runtimeComparisonLaws order outer diff]

theorem set_ordered (write : set m i j v = .ok t) : Ordered t := by
  obtain ⟨_, _, _, _, outer⟩ := set_spec.mp write
  exact Map.set_ordered Map.runtimeComparisonLaws outer

theorem set_ordered_rows (order : Ordered m) (rows : OrderedRows m)
    (write : set m i j v = .ok t) : OrderedRows t := by
  intro a r read
  by_cases same : a = i
  · obtain ⟨_, _, _, inner, outer⟩ := set_spec.mp write
    rw [same, row_written outer] at read
    cases read
    exact Map.set_ordered Map.runtimeComparisonLaws inner
  · rw [row_frame order write same] at read
    exact rows a r read

theorem get_after_set_same (write : set m i j v = .ok t)
    (decoded : decode v = .ok x) : get decode t i j = .ok (some x) := by
  obtain ⟨_, _, _, inner, outer⟩ := set_spec.mp write
  rw [get, row_written outer]
  exact Map.get_after_set_same Map.runtimeComparisonLaws inner decoded

theorem get_after_set_other (order : Ordered m) (rows : OrderedRows m)
    (write : set m i j v = .ok t) (diff : (q, k) ≠ (i, j)) :
    get decode t q k = get decode m q k := by
  by_cases same : q = i
  · subst q
    obtain ⟨a, _, read, inner, outer⟩ := set_spec.mp write
    have away : k ≠ j := fun h => diff (by rw [h])
    rw [get, get, row_written outer, read]
    exact Map.get_after_set_other Map.runtimeComparisonLaws (rows i a read) inner away
  · rw [get, get, row_frame order write same]

theorem get_after_set (order : Ordered m) (rows : OrderedRows m)
    (write : set m i j v = .ok t) (decoded : decode v = .ok x) :
    get decode t q k = if (q, k) = (i, j) then .ok (some x) else get decode m q k := by
  split
  · rename_i eq
    cases eq
    exact get_after_set_same write decoded
  · exact get_after_set_other order rows write (by assumption)

end SorobanLean.SDK.NestedMap

#assert_module_standard_axioms
