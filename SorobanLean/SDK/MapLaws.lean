import SorobanLean.SDK.Map
import SorobanLean.Host.CollectionAbi

/-!
Read and membership laws for the existing ordered SDK map. The model admits
fallible comparisons. Frame laws require total comparison because a write can
change the binary search path even for an unrelated lookup. The decoded
protocol comparator discharges this requirement without extra hypotheses.
All mutation laws are conditional on success, including size and order checks.
-/
namespace SorobanLean.SDK.Map

open SorobanLean.Host
open SorobanLean.Host.MapModel (Entries KeyCompare KeyLt)

structure ComparisonLaws (cmp : KeyCompare κ ε) : Prop where
  total : ∀ a b, ∃ ord, cmp a b = .ok ord
  reflexive : ∀ a, cmp a a = .ok .eq
  reflects : ∀ a b, cmp a b = .ok .eq → a = b
  transitive : ∀ a b c, cmp a b = .ok .lt → cmp b c = .ok .lt → cmp a c = .ok .lt
  reverse : ∀ a b, cmp a b = .ok .lt → cmp b a = .ok .gt

theorem runtimeComparisonLaws : ComparisonLaws (CollectionAbi.cmp (ε := Empty)) where
  total _ _ := ⟨_, rfl⟩
  reflexive _ := congrArg Except.ok (ValueOrder.compareValues_self _)
  reflects a b eq := (ValueOrder.compareValues_eq_iff a b).mp (Except.ok.inj eq)
  transitive a b c ab bc := congrArg Except.ok
    (ValueOrder.compareValues_lt_trans a b c (Except.ok.inj ab) (Except.ok.inj bc))
  reverse a b ab := congrArg Except.ok
    (Std.OrientedCmp.gt_of_lt (Except.ok.inj ab : ValueOrder.compareValues a b = .lt))

variable {cmp : KeyCompare κ ε} {entries next : Entries κ ν}
    {key query : κ} {value : ν} {decode : ν → Except δ α} {x : α} {removed : Option Unit}

private theorem search_total (test : β → Except ε Ordering)
    (total : ∀ entry, ∃ ord, test entry = .ok ord) (values : Array β)
    (base size : Nat) (bound : base + size ≤ values.size) :
    ∃ r, VectorModel.binarySearchRange test values base size bound = .ok r := by
  rw [VectorModel.binarySearchRange]
  split
  · obtain ⟨ord, h⟩ := total (values[base + size / 2]'(by omega))
    simp only [h, Bind.bind, Except.bind, Pure.pure, Except.pure]
    cases ord with
    | lt => exact search_total test total values _ _ (by omega)
    | eq => exact ⟨_, rfl⟩
    | gt => exact search_total test total values _ _ (by omega)
  · exact ⟨_, rfl⟩
termination_by size
decreasing_by all_goals omega

private theorem find_total (laws : ComparisonLaws cmp) (es : Entries κ ν) (q : κ) :
    ∃ r, MapModel.find cmp es q = .ok r := by
  obtain ⟨r,h⟩ := search_total (fun e : κ × ν => cmp e.1 q) (fun e => laws.total e.1 q)
    es.toArray 0 es.length (by simp)
  exact ⟨r, by simp [MapModel.find, h, Except.mapError]⟩

private theorem absent (laws : ComparisonLaws cmp)
    (missing : ∀ v, (query, v) ∉ entries) :
    MapModel.has cmp entries query = .ok false := by
  obtain ⟨r, h⟩ := find_total laws entries query
  cases r with
  | missing _ => exact MapModel.has_missing h
  | found i =>
    obtain ⟨bound, eq⟩ := MapModel.find_equal_key h
    exact False.elim (missing (entries[i]'bound).2 (List.mem_iff_getElem.mpr
      ⟨i, bound, Prod.ext (laws.reflects _ _ eq) rfl⟩))

private theorem present (laws : ComparisonLaws cmp) (sorted : entries.Pairwise (KeyLt cmp))
    (mem : (query, value) ∈ entries) : MapModel.get cmp entries query = .ok value := by
  obtain ⟨i, bound, eq⟩ := List.mem_iff_getElem.mp mem
  simpa only [eq] using MapModel.get_by_ordered_pos sorted bound laws.reflexive laws.reverse

private theorem observe (laws : ComparisonLaws cmp) (sorted : entries.Pairwise (KeyLt cmp))
    (ordered : next.Pairwise (KeyLt cmp))
    (same : ∀ v, (query, v) ∈ next ↔ (query, v) ∈ entries) (decode : ν → Except δ α) :
    get cmp decode next query = get cmp decode entries query ∧
    contains_key cmp next query = contains_key cmp entries query := by
  unfold contains_key
  by_cases hit : ∃ v, (query,v) ∈ entries
  · obtain ⟨v, h⟩ := hit
    have old := present laws sorted h
    have new := present laws ordered ((same v).mpr h)
    rw [get, get, try_get_present _ _ _ _ _ old, try_get_present _ _ _ _ _ new,
      MapModel.has_iff_lookup.mpr ⟨v, old⟩, MapModel.has_iff_lookup.mpr ⟨v, new⟩]
    exact ⟨rfl,rfl⟩
  · have old := absent laws (not_exists.mp hit)
    have new := absent laws (fun v mem => hit ⟨v,(same v).mp mem⟩)
    rw [get_missing _ _ _ _ old, get_missing _ _ _ _ new, old, new]
    exact ⟨rfl,rfl⟩

theorem set_iff_put : set cmp entries key value = .ok next ↔
    MapModel.put cmp entries key value = .ok next := by
  change Except.mapError Error.host (MapModel.put cmp entries key value) = _ ↔ _
  cases MapModel.put cmp entries key value <;> simp [Except.mapError]

theorem set_ordered (laws : ComparisonLaws cmp) (updated : set cmp entries key value = .ok next) :
    next.Pairwise (KeyLt cmp) :=
  MapModel.adjacent_sorted_pairwise laws.transitive next
    (MapModel.put_preserves_order (set_iff_put.mp updated)).2.1

theorem get_after_set_same (laws : ComparisonLaws cmp)
    (updated : set cmp entries key value = .ok next) (decoded : decode value = .ok x) :
    get cmp decode next key = .ok (some x) := by
  rw [get, try_get_after_set decode laws.transitive laws.reflexive laws.reverse updated, decoded]
  rfl

theorem contains_after_set_same (laws : ComparisonLaws cmp)
    (updated : set cmp entries key value = .ok next) : contains_key cmp next key = .ok true := by
  have found := MapModel.get_put_same laws.transitive laws.reflexive laws.reverse (set_iff_put.mp updated)
  rw [contains_key, MapModel.has_iff_lookup.mpr ⟨_, found⟩]
  rfl

private theorem split_membership (laws : ComparisonLaws cmp) {i : Nat}
    (found : MapModel.find cmp entries key = .ok (.found i)) (different : query ≠ key) (v : ν) :
    (query,v) ∈ entries ↔ (query,v) ∈ entries.take i ∨ (query,v) ∈ entries.drop (i+1) := by
  obtain ⟨bound, eq⟩ := MapModel.find_equal_key found
  have ne : (query,v) ≠ entries[i]'bound :=
    fun e => different ((congrArg Prod.fst e).trans (laws.reflects _ _ eq))
  have split := List.take_append_drop i entries
  rw [List.drop_eq_getElem_cons bound] at split
  conv => lhs; rw [← split]
  simp only [List.mem_append, List.mem_cons, ne, false_or]

private theorem set_mem_other (laws : ComparisonLaws cmp)
    (updated : set cmp entries key value = .ok next) (different : query ≠ key) (v : ν) :
    (query,v) ∈ next ↔ (query,v) ∈ entries := by
  obtain ⟨r,h⟩ := find_total laws entries key
  have put := set_iff_put.mp updated
  cases r with
  | found i =>
    simp only [MapModel.put, h, Bind.bind, Except.bind] at put
    rw [split_membership laws h different, (MapModel.from_sorted_spec _ _ _).mp put |>.2.2]
    simp [different]
  | missing i =>
    rw [(MapModel.put_inserts h put).2.1]
    have split := List.mem_append (a := (query,v)) (s := entries.take i) (t := entries.drop i)
    rw [List.take_append_drop] at split
    simp [different,split]

theorem get_after_set_other (laws : ComparisonLaws cmp) (sorted : entries.Pairwise (KeyLt cmp))
    (updated : set cmp entries key value = .ok next) (different : query ≠ key) :
    get cmp decode next query = get cmp decode entries query :=
  (observe laws sorted (set_ordered laws updated) (set_mem_other laws updated different) decode).1

theorem contains_after_set_other (laws : ComparisonLaws cmp) (sorted : entries.Pairwise (KeyLt cmp))
    (updated : set cmp entries key value = .ok next) (different : query ≠ key) :
    contains_key cmp next query = contains_key cmp entries query :=
  (observe laws sorted (set_ordered laws updated) (set_mem_other laws updated different)
    (fun v => Except.ok (ε := Unit) v)).2

private theorem removed_cases (laws : ComparisonLaws cmp)
    (updated : remove cmp entries key = .ok (removed, next)) :
    (MapModel.has cmp entries key = .ok false ∧ next = entries) ∨
    MapModel.del cmp entries key = .ok next := by
  obtain ⟨r,h⟩ := find_total laws entries key
  cases r with
  | missing _ =>
    have miss := MapModel.has_missing h
    rw [remove_missing _ _ _ miss] at updated
    exact .inl ⟨miss, (congrArg Prod.snd (Except.ok.inj updated)).symm⟩
  | found _ =>
    right
    rw [remove, contains_key, MapModel.has_found h] at updated
    change (do
      let m ← (MapModel.del cmp entries key).mapError Error.host
      pure (some (), m)) = Except.ok (removed, next) at updated
    cases del : MapModel.del cmp entries key <;>
      simp [del, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure] at updated
    exact congrArg Except.ok updated.2

theorem remove_ordered (laws : ComparisonLaws cmp) (sorted : entries.Pairwise (KeyLt cmp))
    (updated : remove cmp entries key = .ok (removed, next)) : next.Pairwise (KeyLt cmp) := by
  rcases removed_cases laws updated with ⟨_,rfl⟩ | deleted
  · exact sorted
  obtain ⟨r,h⟩ := find_total laws entries key
  cases r with
  | missing _ => simp [MapModel.del_missing h] at deleted
  | found _ =>
    exact MapModel.adjacent_sorted_pairwise laws.transitive _
      (MapModel.del_removes h deleted).2.2.2

private theorem absent_after_remove (laws : ComparisonLaws cmp) (sorted : entries.Pairwise (KeyLt cmp))
    (updated : remove cmp entries key = .ok (removed, next)) :
    MapModel.has cmp next key = .ok false := by
  rcases removed_cases laws updated with ⟨miss,rfl⟩ | deleted
  · exact miss
  · exact absent laws fun v mem =>
      MapModel.del_key_absent sorted laws.reflexive laws.reflects deleted (key,v) mem rfl

theorem get_after_remove_same (laws : ComparisonLaws cmp) (sorted : entries.Pairwise (KeyLt cmp))
    (updated : remove cmp entries key = .ok (removed, next)) :
    get cmp decode next key = .ok none :=
  get_missing _ _ _ _ (absent_after_remove laws sorted updated)

theorem contains_after_remove_same (laws : ComparisonLaws cmp) (sorted : entries.Pairwise (KeyLt cmp))
    (updated : remove cmp entries key = .ok (removed, next)) :
    contains_key cmp next key = .ok false := by
  rw [contains_key, absent_after_remove laws sorted updated]
  rfl

private theorem remove_mem_other (laws : ComparisonLaws cmp)
    (updated : remove cmp entries key = .ok (removed, next)) (different : query ≠ key) (v : ν) :
    (query,v) ∈ next ↔ (query,v) ∈ entries := by
  rcases removed_cases laws updated with ⟨_,rfl⟩ | deleted
  · rfl
  obtain ⟨r,h⟩ := find_total laws entries key
  cases r with
  | missing _ => simp [MapModel.del_missing h] at deleted
  | found _ =>
    rw [split_membership laws h different, (MapModel.del_removes h deleted).2.1,
      List.eraseIdx_eq_take_drop_succ, List.mem_append]

theorem get_after_remove_other (laws : ComparisonLaws cmp) (sorted : entries.Pairwise (KeyLt cmp))
    (updated : remove cmp entries key = .ok (removed, next)) (different : query ≠ key) :
    get cmp decode next query = get cmp decode entries query :=
  (observe laws sorted (remove_ordered laws sorted updated)
    (remove_mem_other laws updated different) decode).1

theorem contains_after_remove_other (laws : ComparisonLaws cmp) (sorted : entries.Pairwise (KeyLt cmp))
    (updated : remove cmp entries key = .ok (removed, next)) (different : query ≠ key) :
    contains_key cmp next query = contains_key cmp entries query :=
  (observe laws sorted (remove_ordered laws sorted updated) (remove_mem_other laws updated different)
    (fun v => Except.ok (ε := Unit) v)).2

end SorobanLean.SDK.Map
