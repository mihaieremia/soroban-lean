import SorobanLean.SDK.MapLaws
import SorobanLean.SDK.StorageCodecs

/-!
Symbolic observations of successful SDK operations. A read at a symbolic key
can be reduced to the previous state or a concrete result. Observations in
the previous state keep the original error channel, including footprint and
conversion failures. The same typed key and value codecs must be used at
every step. For distinct codecs use the encoded-slot laws in StorageCodecs.
-/
namespace SorobanLean.SDK.KeyReasoning

open SorobanLean.Host (RuntimeVal)
open SorobanLean.Host.Storage (Durability)
open StorageCodecs

variable {κ ν : Type} [DecidableEq κ] {kc : KeyCodec κ} {vc : ValCodec ν}
  {d : Durability} {k : κ} {v : ν}

omit [DecidableEq κ] in
private theorem separate {C : Type} {ctx : Host.Storage.Context C RuntimeVal}
    {d' : Durability} {q : κ} (different : ¬ (q = k ∧ d' = d)) :
    ctx.slot d' (kc.encode q) ≠ ctx.slot d (kc.encode k) :=
  fun eq => different ⟨kc.injective (congrArg Host.Storage.Slot.key eq),
    congrArg Host.Storage.Slot.durability eq⟩

section SDK

variable {C : Type} [DecidableEq C] {ctx : Host.Storage.Context C RuntimeVal}
  {s t : Host.Storage.State C RuntimeVal RuntimeVal}

theorem afterSet (h : Storage.set ctx s d (toStorageCodec kc vc) k v = .ok t)
    (d' : Durability) (q : κ) :
    Storage.get ctx t d' (toStorageCodec kc vc) q =
      if q = k ∧ d' = d then .ok (some v)
      else Storage.get ctx s d' (toStorageCodec kc vc) q := by
  split
  · next same =>
      obtain ⟨rfl, rfl⟩ := same
      exact get_after_set_same _ _ _ _ _ _ _ _ h
  · next diff =>
      exact get_after_set_ne_slot _ _ _ _ _ _ _ _ _ _ _ _ (separate diff) h

theorem afterRemove (h : Storage.remove ctx s d (toStorageCodec kc vc) k = .ok t)
    (d' : Durability) (q : κ) :
    Storage.get ctx t d' (toStorageCodec kc vc) q =
      if q = k ∧ d' = d then .ok none
      else Storage.get ctx s d' (toStorageCodec kc vc) q := by
  split
  · next same =>
      obtain ⟨rfl, rfl⟩ := same
      exact get_after_remove_same _ _ _ _ _ _ _ h
  · next diff =>
      exact get_after_remove_ne_slot _ _ _ _ _ _ _ _ _ _ _ (separate diff) h

theorem afterUpdate {f : Option ν → ν}
    (h : Storage.update ctx s d (toStorageCodec kc vc) k f = .ok (v, t))
    (d' : Durability) (q : κ) :
    Storage.get ctx t d' (toStorageCodec kc vc) q =
      if q = k ∧ d' = d then .ok (some v)
      else Storage.get ctx s d' (toStorageCodec kc vc) q := by
  obtain ⟨_, _, _, write⟩ := Storage.update_success_iff.mp h
  exact afterSet write d' q

end SDK

section Ledger

variable {ctx : Host.LedgerState.Context} {s t : Host.LedgerState.State}

theorem afterLedgerSet (h : ledgerSet ctx s d kc vc k v = .ok t)
    (d' : Durability) (q : κ) :
    ledgerGet ctx t d' kc vc q =
      if q = k ∧ d' = d then .ok (some v) else ledgerGet ctx s d' kc vc q := by
  split
  · next same =>
      obtain ⟨rfl, rfl⟩ := same
      exact ledgerGet_after_ledgerSet_same _ _ _ _ _ _ _ _ h
  · next diff =>
      exact ledgerGet_after_ledgerSet_ne_slot _ _ _ _ _ _ _ _ _ _ _ _ (separate diff) h

theorem afterLedgerRemove (h : ledgerRemove ctx s d kc vc k = .ok t)
    (d' : Durability) (q : κ) :
    ledgerGet ctx t d' kc vc q =
      if q = k ∧ d' = d then .ok none else ledgerGet ctx s d' kc vc q := by
  split
  · next same =>
      obtain ⟨rfl, rfl⟩ := same
      exact ledgerGet_after_ledgerRemove_same _ _ _ _ _ _ _ h
  · next diff =>
      exact ledgerGet_after_ledgerRemove_ne_slot _ _ _ _ _ _ _ _ _ _ _ (separate diff) h

end Ledger

section Maps

open SorobanLean.Host.MapModel (Entries KeyCompare KeyLt)

variable {K V : Type} [DecidableEq K] {cmp : KeyCompare K ε} {a b : Entries K V}
  {key : K} {value : V} {decode : V → Except δ α} {x : α}

/-- Read an ordered SDK map after a write. Decoding the written value is
required only for reads, never for membership queries. -/
theorem afterMapSet (laws : Map.ComparisonLaws cmp) (sorted : a.Pairwise (KeyLt cmp))
    (write : Map.set cmp a key value = .ok b) (decoded : decode value = .ok x) (q : K) :
    Map.get cmp decode b q =
      if q = key then .ok (some x) else Map.get cmp decode a q := by
  split
  · next same =>
      subst q
      exact Map.get_after_set_same laws write decoded
  · next other => exact Map.get_after_set_other laws sorted write other

theorem containsAfterMapSet (laws : Map.ComparisonLaws cmp) (sorted : a.Pairwise (KeyLt cmp))
    (write : Map.set cmp a key value = .ok b) (q : K) :
    Map.contains_key cmp b q =
      if q = key then .ok true else Map.contains_key cmp a q := by
  split
  · next same =>
      subst q
      exact Map.contains_after_set_same laws write
  · next other => exact Map.contains_after_set_other laws sorted write other

variable {removed : Option Unit}

theorem afterMapRemove (laws : Map.ComparisonLaws cmp) (sorted : a.Pairwise (KeyLt cmp))
    (remove : Map.remove cmp a key = .ok (removed, b)) (reader : V → Except δ α) (q : K) :
    Map.get cmp reader b q =
      if q = key then .ok none else Map.get cmp reader a q := by
  split
  · next same =>
      subst q
      exact Map.get_after_remove_same laws sorted remove
  · next other => exact Map.get_after_remove_other laws sorted remove other

theorem containsAfterMapRemove (laws : Map.ComparisonLaws cmp) (sorted : a.Pairwise (KeyLt cmp))
    (remove : Map.remove cmp a key = .ok (removed, b)) (q : K) :
    Map.contains_key cmp b q =
      if q = key then .ok false else Map.contains_key cmp a q := by
  split
  · next same =>
      subst q
      exact Map.contains_after_remove_same laws sorted remove
  · next other => exact Map.contains_after_remove_other laws sorted remove other

omit [DecidableEq κ] in
/-- Move a comparison between encoded keys back to their typed identities.
The same injective encoder must occur on both sides. -/
theorem encodedEq (c : KeyCodec κ) (a b : κ) : c.encode a = c.encode b ↔ a = b :=
  ⟨fun h => c.injective h, congrArg c.encode⟩

end Maps

/-- Supply applied read laws, e.g. `srbl_keys [afterSet h₁, afterRemove h₂]`.
The simplifier expands the supplied trace. Congruence and case splitting then
handle the remaining key and durability equalities. -/
macro "srbl_keys" "[" hs:term,+ "]" : tactic =>
  `(tactic| (simp only [$[$hs:term],*] <;> grind [= encodedEq]))

#assert_module_standard_axioms

end SorobanLean.SDK.KeyReasoning
