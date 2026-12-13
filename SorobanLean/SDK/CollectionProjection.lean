import SorobanLean.SDK.CollectionCodecs
import SorobanLean.SDK.StoredMap
import SorobanLean.SDK.NestedPreservation

/-! A canonical typed projection discharges the initial representation premise
of StoredMap. Reads are actual SDK model binary searches, not list scans. -/
namespace SorobanLean.SDK.StorageCodecs.OrderedMap
open SorobanLean.Host
variable {κ α : Type} (key : ValCodec κ) (value : ValCodec α)

private theorem has_total (m : CollectionAbi.Entries) (q : RuntimeVal) :
    ∃ b, CollectionAbi.mapHas m q = .ok b := by
  unfold CollectionAbi.mapHas MapModel.has MapModel.find
  cases VectorModel.binarySearchRange
    (fun p : RuntimeVal × RuntimeVal => CollectionAbi.cmp (ε := Empty) p.1 q)
    m.toArray 0 m.length (by simp) with
  | error err => exact nomatch err
  | ok r => exact ⟨_, rfl⟩

def schema : StoredMap.Schema κ α := ⟨key.toKeyCodec, value⟩

variable [BEq κ] [LawfulBEq κ]

theorem represents (xs : OrderedMap key α) :
    StoredMap.Represents (schema key value) (entries key value xs) (fun k => xs.val.lookup k) := by
  refine ⟨ordered key value xs, ?_⟩
  intro k
  change Map.get StoredMap.cmp value.decode (entries key value xs) (key.encode k) =
    .ok (xs.val.lookup k)
  cases q : xs.val.lookup k with
  | some a =>
    obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp q
    have mem : (k, a) ∈ xs.val := by rw [eq]; simp
    have hit : CollectionAbi.mapGet (entries key value xs) (key.encode k) = .ok (value.encode a) :=
      (CollectionAbi.mapGet_iff_mem (ordered key value xs)).mpr
        (List.mem_map.mpr ⟨(k, a), mem, rfl⟩)
    rw [Map.get, Map.try_get_present _ _ _ _ _ hit, value.roundtrip]
    rfl
  | none =>
    obtain ⟨b,h⟩ := has_total (entries key value xs) (key.encode k)
    cases b with
    | false => exact Map.get_missing _ _ _ _ h
    | true =>
      obtain ⟨v,got⟩ := CollectionAbi.mapHas_iff_get.mp h
      obtain ⟨p,mem,eq⟩ := List.mem_map.mp ((CollectionAbi.mapGet_iff_mem
        (ordered key value xs)).mp got)
      have same : p.1 = k := key.injective (congrArg Prod.fst eq)
      have diff := List.lookup_eq_none_iff.mp q p mem
      simp [same] at diff

theorem decoded_represents {raw : RuntimeVal} {xs : OrderedMap key α}
    (h : (ValCodec.sdkMap key value).decode raw = .ok xs) :
    ∃ m, Map.try_from_val raw = .ok m ∧
      StoredMap.Represents (schema key value) m (fun k => xs.val.lookup k) := by
  rw [← canonical key value h]
  exact ⟨_, rfl, represents key value xs⟩

/-- A successful typed ledger write supplies all initial lookup and size premises
for subsequent batch edits. Neither lookup success nor key order is postulated. -/
theorem stored_after_write {σ : Type} (cell : StoredMap.Cell σ)
    (xs : OrderedMap key α) {s t : LedgerState.State}
    (put : ledgerSet cell.ctx s cell.durability cell.codec (ValCodec.sdkMap key value)
      cell.key xs = .ok t) :
    StoredMap.Bounded (schema key value) cell t (fun k => xs.val.lookup k) xs.val.length := by
  refine ⟨entries key value xs, ?_, represents key value xs, by simp [entries]⟩
  exact ledgerGet_after_ledgerSet_same cell.ctx s t cell.durability cell.codec
    StoredMap.outer cell.key (entries key value xs) put

/-- An arbitrary batch can follow the initial write given ledger access and
worst-case capacity. Repeated keys are interpreted by a left fold. -/
theorem edit_after_write [DecidableEq κ] {σ : Type} (cell : StoredMap.Cell σ)
    (xs : OrderedMap key α) {s t : LedgerState.State}
    (put : ledgerSet cell.ctx s cell.durability cell.codec (ValCodec.sdkMap key value)
      cell.key xs = .ok t) (edits : List (StoredMap.Edit κ α))
    (access : StoredMap.Writable cell) (room : xs.val.length + edits.length < 2^32) :
    ∃ u, StoredMap.commit (schema key value) cell t edits = some u ∧
      StoredMap.Bounded (schema key value) cell u
        (edits.foldl StoredMap.update (fun k => xs.val.lookup k)) (xs.val.length + edits.length) :=
  StoredMap.commit_available _ _ edits (stored_after_write key value cell xs put) access room

section Nested
variable {ι : Type} (outer : ValCodec ι)

def nestedSchema : NestedPreservation.Schema ι κ α :=
  ⟨outer.toKeyCodec, key.toKeyCodec, value⟩

omit [BEq κ] [LawfulBEq κ] in
/-- All raw lookups into an encoded nested map agree with a typed lookup
followed by projecting the inner map back to its ordered runtime entries.
This includes keys outside the image of the supplied outer key codec. -/
theorem nested_row (xs : OrderedMap outer (OrderedMap key α)) (q : RuntimeVal) :
    let m := entries outer (ValCodec.sdkMap key value) xs
    ∃ row : Option (OrderedMap key α),
      Map.get NestedMap.compareKey (ValCodec.sdkMap key value).decode m q = .ok row ∧
      NestedMap.row m q = .ok (row.elim [] (entries key value)) ∧
      CollectionAbi.Ordered (row.elim [] (entries key value)) := by
  let m := entries outer (ValCodec.sdkMap key value) xs
  obtain ⟨b,h⟩ := has_total m q
  cases b with
  | false =>
    refine ⟨none, Map.get_missing _ _ _ _ h, ?_, .nil⟩
    rw [NestedMap.row, Map.get_missing _ _ _ _ h]
    rfl
  | true =>
    obtain ⟨raw,hit⟩ := CollectionAbi.mapHas_iff_get.mp h
    obtain ⟨p,_,eq⟩ := List.mem_map.mp ((CollectionAbi.mapGet_iff_mem
      (ordered outer (ValCodec.sdkMap key value) xs)).mp hit)
    have same : (ValCodec.sdkMap key value).encode p.2 = raw := congrArg Prod.snd eq
    subst raw
    refine ⟨some p.2, ?_, ?_, ordered key value p.2⟩
    · rw [Map.get, Map.try_get_present _ _ _ _ _ hit, (ValCodec.sdkMap key value).roundtrip]
      rfl
    · rw [NestedMap.row, Map.get, Map.try_get_present _ _ _ _ _ hit]
      rfl

variable [BEq ι] [LawfulBEq ι]

theorem nested_represents (xs : OrderedMap outer (OrderedMap key α)) :
    NestedPreservation.Represents (nestedSchema key value outer)
      (entries outer (ValCodec.sdkMap key value) xs)
      (fun p => (xs.val.lookup p.1).bind (fun ys => ys.val.lookup p.2)) := by
  refine ⟨ordered _ _ _, ?_, ?_⟩
  · intro i r h
    obtain ⟨_,_,row,ord⟩ := nested_row key value outer xs i
    cases Except.ok.inj (h.symm.trans row)
    exact ord
  · intro p
    obtain ⟨result,got,row,_⟩ := nested_row key value outer xs (outer.encode p.1)
    have eq := Except.ok.inj (got.symm.trans
      ((represents outer (ValCodec.sdkMap key value) xs).2 p.1))
    rw [NestedPreservation.read, NestedMap.get]
    simp only [nestedSchema, ValCodec.toKeyCodec, row, Bind.bind, Except.bind]
    change result = xs.val.lookup p.1 at eq
    rw [← eq]
    cases result with
    | none => exact (StoredMap.empty (schema key value)).2 p.2
    | some ys => exact (represents key value ys).2 p.2

variable {σ : Type} (cell : StoredMap.Cell σ)
  (xs : OrderedMap outer (OrderedMap key α)) {s t u : LedgerState.State}

theorem nested_stored_after_write
    (put : ledgerSet cell.ctx s cell.durability cell.codec
      (ValCodec.sdkMap outer (ValCodec.sdkMap key value)) cell.key xs = .ok t) :
    NestedPreservation.Stored (nestedSchema key value outer) cell t
      (fun p => (xs.val.lookup p.1).bind (fun ys => ys.val.lookup p.2)) := by
  refine ⟨_, ?_, nested_represents key value outer xs⟩
  exact ledgerGet_after_ledgerSet_same cell.ctx s t cell.durability cell.codec
    StoredMap.outer cell.key (entries outer (ValCodec.sdkMap key value) xs) put

/-- Reloading a successfully committed nested batch returns the left-fold
value for every pair of typed keys. No row-order or lookup premises remain. -/
theorem nested_readback [DecidableEq ι] [DecidableEq κ]
    (put : ledgerSet cell.ctx s cell.durability cell.codec
      (ValCodec.sdkMap outer (ValCodec.sdkMap key value)) cell.key xs = .ok t)
    (edits : List (NestedPreservation.Edit ι κ α))
    (commit : NestedPreservation.commit (nestedSchema key value outer) cell t edits = .ok u) :
    ∃ raw, StoredMap.load cell u = .ok (some raw) ∧
      ∀ k, NestedPreservation.read (nestedSchema key value outer) raw k =
        .ok (edits.foldl NestedPreservation.update
          (fun p => (xs.val.lookup p.1).bind (fun ys => ys.val.lookup p.2)) k) :=
  NestedPreservation.committed_readback _ _ edits
    (nested_stored_after_write key value outer cell xs put) commit

end Nested
end SorobanLean.SDK.StorageCodecs.OrderedMap
#assert_module_standard_axioms
