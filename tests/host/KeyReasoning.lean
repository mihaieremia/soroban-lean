import SorobanLean.SDK.KeyReasoning

namespace KeyReasoningTests

open SorobanLean SorobanLean.SDK.StorageCodecs SorobanLean.SDK.KeyReasoning
open SorobanLean.Host (RuntimeVal)

section SDK
variable {C K V : Type} [DecidableEq C] [DecidableEq K]
  {c : Host.Storage.Context C RuntimeVal}
  {a b z : Host.Storage.State C RuntimeVal RuntimeVal}
  {kc : KeyCodec K} {vc : ValCodec V} {i j q : K} {x y : V}
  {d e : Host.Storage.Durability}

/-- No distinctness precondition. Both equality cases must be covered. -/
theorem revisit
    (first : SDK.Storage.set c a d (toStorageCodec kc vc) i x = .ok b)
    (last : SDK.Storage.set c b d (toStorageCodec kc vc) j y = .ok z) :
    SDK.Storage.get c z d (toStorageCodec kc vc) i = .ok (some (if i = j then y else x)) := by
  -- A postcondition which silently assumes distinct keys must remain open.
  fail_if_success
    have unchanged : SDK.Storage.get c z d (toStorageCodec kc vc) i = .ok (some x) := by
      srbl_keys [afterSet first, afterSet last]
  srbl_keys [afterSet first, afterSet last]

theorem framed (away : i ≠ q) (also : q ≠ j)
    (first : SDK.Storage.set c a d (toStorageCodec kc vc) i x = .ok b)
    (last : SDK.Storage.remove c b e (toStorageCodec kc vc) j = .ok z) :
    SDK.Storage.get c z d (toStorageCodec kc vc) q =
      SDK.Storage.get c a d (toStorageCodec kc vc) q := by
  srbl_keys [afterSet first, afterRemove last]

theorem updatedThenRemoved {f : Option V → V}
    (update : SDK.Storage.update c a d (toStorageCodec kc vc) i f = .ok (x, b))
    (remove : SDK.Storage.remove c b e (toStorageCodec kc vc) i = .ok z) :
    SDK.Storage.get c z d (toStorageCodec kc vc) i =
      .ok (if e = d then none else some x) := by
  srbl_keys [afterUpdate update, afterRemove remove]

end SDK

section Ledger
variable {c : Host.LedgerState.Context} {a b z : Host.LedgerState.State}
  {i j : UInt32}

theorem distinctDurability
    (first : ledgerSet c a .persistent KeyCodec.u32 ValCodec.bool i true = .ok b)
    (last : ledgerRemove c b .temporary KeyCodec.u32 ValCodec.bool j = .ok z) :
    ledgerGet c z .persistent KeyCodec.u32 ValCodec.bool i = .ok (some true) := by
  srbl_keys [afterLedgerSet first, afterLedgerRemove last]

theorem pairedKey {n m : UInt64}
    (h : i ≠ j ∨ n ≠ m)
    (first : ledgerSet c a .persistent (KeyCodec.pair KeyCodec.u32 KeyCodec.u64)
      ValCodec.bool (i, n) true = .ok b) :
    ledgerGet c b .persistent (KeyCodec.pair KeyCodec.u32 KeyCodec.u64) ValCodec.bool (j, m) =
      ledgerGet c a .persistent (KeyCodec.pair KeyCodec.u32 KeyCodec.u64) ValCodec.bool (j, m) := by
  srbl_keys [afterLedgerSet first]

end Ledger

section Maps

open SorobanLean.SDK.Map (runtimeComparisonLaws set_ordered)
open SorobanLean.Host.MapModel (Entries KeyLt)

private abbrev cmp := Host.CollectionAbi.cmp (ε := Empty)

variable {a b z : Entries RuntimeVal RuntimeVal}
  {K V : Type} {kc : KeyCodec K} {vc : ValCodec V}
  {i j : K} {x y : V} {r : Option Unit}

theorem typedRead [DecidableEq K] (sorted : a.Pairwise (KeyLt cmp))
    (one : SDK.Map.set cmp a (kc.encode i) (vc.encode x) = .ok b)
    (two : SDK.Map.set cmp b (kc.encode j) (vc.encode y) = .ok z) :
    SDK.Map.get cmp vc.decode z (kc.encode i) = .ok (some (if i = j then y else x)) := by
  have middle := set_ordered runtimeComparisonLaws one
  srbl_keys [afterMapSet runtimeComparisonLaws sorted one (vc.roundtrip x),
    afterMapSet runtimeComparisonLaws middle two (vc.roundtrip y)]

theorem memberAfterRemove (sorted : a.Pairwise (KeyLt cmp)) (distinct : j ≠ i)
    (one : SDK.Map.set cmp a (kc.encode i) (vc.encode x) = .ok b)
    (two : SDK.Map.remove cmp b (kc.encode j) = .ok (r, z)) :
    SDK.Map.contains_key cmp z (kc.encode i) = .ok true ∧
      SDK.Map.get cmp vc.decode z (kc.encode i) = .ok (some x) := by
  have middle := set_ordered runtimeComparisonLaws one
  srbl_keys [containsAfterMapSet runtimeComparisonLaws sorted one,
    containsAfterMapRemove runtimeComparisonLaws middle two,
    afterMapSet runtimeComparisonLaws sorted one (vc.roundtrip x),
    afterMapRemove runtimeComparisonLaws middle two vc.decode]

theorem removed (sorted : a.Pairwise (KeyLt cmp)) (aliasing : i = j)
    (two : SDK.Map.remove cmp a (kc.encode j) = .ok (r, z)) :
    SDK.Map.contains_key cmp z (kc.encode i) = .ok false := by
  srbl_keys [containsAfterMapRemove runtimeComparisonLaws sorted two]

end Maps

#assert_module_standard_axioms

end KeyReasoningTests
