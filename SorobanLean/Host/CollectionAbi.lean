import SorobanLean.Host.MapModel
import SorobanLean.Host.ValueOrder

/-!
Protocol 30 map lookup and vector search on admitted, decoded host objects.
The order is fixed by the represented Soroban values. Vector searches return
the actual decoded Val or raw u64 of the corresponding import. Guest handle
translation, depth limits and execution charges are outside this layer.
-/
namespace SorobanLean.Host.CollectionAbi

open ValueOrder

abbrev Entries := MapModel.Entries RuntimeVal RuntimeVal
abbrev MapError := MapModel.Error Empty

def cmp {ε : Type} (a b : RuntimeVal) : Except ε Ordering :=
  .ok (compareValues a b)

def mapPut (entries : Entries) (key value : RuntimeVal) : Except MapError Entries :=
  MapModel.put cmp entries key value

def mapGet (entries : Entries) (key : RuntimeVal) : Except MapError RuntimeVal :=
  MapModel.get cmp entries key

def mapDel (entries : Entries) (key : RuntimeVal) : Except MapError Entries :=
  MapModel.del cmp entries key

def mapHas (entries : Entries) (key : RuntimeVal) : Except MapError Bool :=
  MapModel.has cmp entries key

/-- Strict order of decoded keys in a host map. -/
def Ordered (entries : Entries) : Prop :=
  entries.Pairwise (MapModel.KeyLt (cmp (ε := Empty)))

private theorem transitive (a b c : RuntimeVal) (ab : cmp (ε := Empty) a b = .ok .lt)
    (bc : cmp (ε := Empty) b c = .ok .lt) : cmp (ε := Empty) a c = .ok .lt :=
  congrArg Except.ok (compareValues_lt_trans a b c (Except.ok.inj ab) (Except.ok.inj bc))

private theorem reflexive (a : RuntimeVal) : cmp (ε := Empty) a a = .ok .eq :=
  congrArg Except.ok (compareValues_self _)

private theorem reverse (a b : RuntimeVal) (ab : cmp (ε := Empty) a b = .ok .lt) :
    cmp (ε := Empty) b a = .ok .gt :=
  congrArg Except.ok (Std.OrientedCmp.gt_of_lt (Except.ok.inj ab : compareValues a b = .lt))

theorem mapGet_put {entries result : Entries} {key value : RuntimeVal}
    (updated : mapPut entries key value = .ok result) :
    mapGet result key = .ok value :=
  MapModel.get_put_same transitive reflexive reverse updated

theorem mapHas_iff_get {entries : Entries} {key : RuntimeVal} :
    mapHas entries key = .ok true ↔ ∃ value, mapGet entries key = .ok value :=
  MapModel.has_iff_lookup

theorem mapGet_iff_mem {entries : Entries} {key value : RuntimeVal}
    (ordered : Ordered entries) : mapGet entries key = .ok value ↔ (key, value) ∈ entries := by
  constructor
  · intro read
    unfold mapGet at read
    cases h : MapModel.find (cmp (ε := Empty)) entries key with
    | error err => simp [MapModel.get, h, Bind.bind, Except.bind] at read
    | ok r =>
      cases r with
      | missing _ => simp [MapModel.get_missing h] at read
      | found index =>
        obtain ⟨bound, equal⟩ := MapModel.find_equal_key h
        have keyEq := (compareValues_eq_iff _ _).mp (Except.ok.inj equal)
        obtain ⟨_, result⟩ := MapModel.get_found h
        have valueEq := Except.ok.inj (result.symm.trans read)
        exact List.mem_iff_getElem.mpr ⟨index, bound, Prod.ext keyEq valueEq⟩
  · intro mem
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
    simpa only [mapGet, eq] using MapModel.get_by_ordered_pos ordered hi reflexive reverse

theorem mapPut_ordered {entries result : Entries} {key value : RuntimeVal}
    (updated : mapPut entries key value = .ok result) :
    Ordered result ∧ (MapModel.keys result).Nodup := by
  have strict := MapModel.adjacent_sorted_pairwise transitive result
    (MapModel.put_preserves_order updated).2.1
  exact ⟨strict, MapModel.ordered_keys_distinct strict reflexive⟩

theorem mapDel_absent {entries result : Entries} {key : RuntimeVal} (ordered : Ordered entries)
    (deleted : mapDel entries key = .ok result) : mapHas result key ≠ .ok true := by
  have absent := MapModel.del_key_absent ordered reflexive
    (fun a b eq => (compareValues_eq_iff a b).mp (Except.ok.inj eq)) deleted
  unfold mapHas MapModel.has
  cases h : MapModel.find cmp result key with
  | error _ => simp [Except.map]
  | ok r =>
    cases r with
    | missing _ => simp [Except.map]
    | found index =>
      obtain ⟨bound, equal⟩ := MapModel.find_equal_key h
      exact False.elim (absent _ (List.getElem_mem bound)
        ((compareValues_eq_iff _ _).mp (Except.ok.inj equal)))

private def indexVal : Option Nat → Except VectorModel.Error RuntimeVal
  | none => .ok .void
  | some i => if i < 2^32 then .ok (.u32 (BitVec.ofNat 32 i)) else .error .arithDomain

def vecFirstIndexOf (values : List RuntimeVal) (needle : RuntimeVal) :
    Except VectorModel.Error RuntimeVal :=
  (VectorModel.firstIndexOf cmp values needle).bind indexVal

def vecLastIndexOf (values : List RuntimeVal) (needle : RuntimeVal) :
    Except VectorModel.Error RuntimeVal :=
  (VectorModel.lastIndexOf cmp values needle).bind indexVal

def vecBinarySearch (values : List RuntimeVal) (needle : RuntimeVal) :
    Except VectorModel.Error (BitVec 64) :=
  (VectorModel.binarySearch cmp values needle).bind VectorModel.packBinarySearch

private theorem indexVal_ok {search : Except VectorModel.Error (Option Nat)} {word : BitVec 32}
    (found : search.bind indexVal = .ok (.u32 word)) : search = .ok (some word.toNat) := by
  cases search with
  | error _ => contradiction
  | ok r =>
    cases r with
    | none => simp [Except.bind, indexVal] at found
    | some i =>
      by_cases fits : i < 2^32
      · simp [Except.bind, indexVal, fits] at found
        subst word
        simp [Nat.mod_eq_of_lt fits]
      · simp [Except.bind, indexVal, fits] at found

private theorem distinct {values : List RuntimeVal} {needle : RuntimeVal}
    (others : ∀ x ∈ values, ∃ o, cmp (ε := VectorModel.Error) needle x = .ok o ∧ o ≠ .eq) :
    needle ∉ values := by
  intro mem
  obtain ⟨o, tested, ne⟩ := others needle mem
  exact ne (by simpa [cmp] using tested.symm)

theorem vecFirstIndexOf_found {values : List RuntimeVal} {needle : RuntimeVal} {word : BitVec 32}
    (found : vecFirstIndexOf values needle = .ok (.u32 word)) :
    ∃ before after, values = before ++ needle :: after ∧ word.toNat = before.length ∧
      needle ∉ before := by
  obtain ⟨before, value, after, shape, index, eq, others⟩ :=
    VectorModel.first_index_of_found (indexVal_ok found)
  obtain rfl := (compareValues_eq_iff needle value).mp (Except.ok.inj eq)
  exact ⟨before, after, shape, index, distinct others⟩

theorem vecLastIndexOf_found {values : List RuntimeVal} {needle : RuntimeVal} {word : BitVec 32}
    (found : vecLastIndexOf values needle = .ok (.u32 word)) :
    ∃ before after, values = before ++ needle :: after ∧ word.toNat = before.length ∧
      needle ∉ after := by
  obtain ⟨before, value, after, shape, index, eq, others⟩ :=
    VectorModel.last_index_of_found (indexVal_ok found)
  obtain rfl := (compareValues_eq_iff needle value).mp (Except.ok.inj eq)
  exact ⟨before, after, shape, index, distinct others⟩

private theorem search_total (values : Array RuntimeVal) (needle : RuntimeVal)
    (base size : Nat) (bound : base + size ≤ values.size) :
    ∃ r, VectorModel.binarySearchRange (fun probe => cmp (ε := VectorModel.Error) probe needle)
      values base size bound = .ok r := by
  rw [VectorModel.binarySearchRange]
  split
  · simp only [cmp, Bind.bind, Except.bind, Pure.pure, Except.pure]
    split
    · exact search_total _ _ _ _ (by omega)
    · exact ⟨_, rfl⟩
    · exact search_total _ _ _ _ (by omega)
  · exact ⟨_, rfl⟩
termination_by size
decreasing_by all_goals omega

theorem vecBinarySearch_total (values : List RuntimeVal) (needle : RuntimeVal)
    (fits : values.length < 2^32) :
    ∃ word, vecBinarySearch values needle = .ok word := by
  have total : ∃ r, VectorModel.binarySearch (cmp (ε := VectorModel.Error)) values needle = .ok r :=
    search_total values.toArray needle 0 values.length (by simp)
  obtain ⟨r, search⟩ := total
  have valid := Nat.lt_of_le_of_lt (VectorModel.binary_search_index_bound search) fits
  simp [vecBinarySearch, search, Except.bind, VectorModel.packBinarySearch, valid]

/-- The high word is the hit flag and the low word is the index. A hit always
points to the requested value, including in an unsorted input. -/
theorem vecBinarySearch_spec {values : List RuntimeVal} {needle : RuntimeVal} {word : BitVec 64}
    (success : vecBinarySearch values needle = .ok word) :
    (word.toNat / 2^32 = 1 ∧ values[word.toNat % 2^32]? = some needle) ∨
    (word.toNat / 2^32 = 0 ∧ word.toNat ≤ values.length ∧
      VectorModel.binarySearch (cmp (ε := VectorModel.Error)) values needle =
        .ok (.missing word.toNat)) := by
  unfold vecBinarySearch at success
  cases h : VectorModel.binarySearch (cmp (ε := VectorModel.Error)) values needle with
  | error _ => simp [h, Except.bind] at success
  | ok r =>
    simp only [h, Except.bind] at success
    have fits : r.index < 2^32 := by
      apply Classical.byContradiction
      intro outside
      rw [VectorModel.pack_binary_search_overflow _ (Nat.le_of_not_gt outside)] at success
      contradiction
    have bound := VectorModel.binary_search_index_bound h
    cases r with
    | found i =>
      rw [VectorModel.pack_binary_search_found i fits] at success
      replace success := Except.ok.inj success
      subst word
      obtain ⟨valid, equal⟩ := VectorModel.binary_search_found h
      have eq := (compareValues_eq_iff _ _).mp (Except.ok.inj equal)
      change i < 2^32 at fits
      left
      simp only [BitVec.toNat_ofNat]
      rw [show (i + 2^32) % 2^64 = i + 2^32 by omega,
          show (i + 2^32) % 2^32 = i by omega]
      exact ⟨by omega, by simp [getElem?_pos, valid, eq]⟩
    | missing i =>
      rw [VectorModel.pack_binary_search_missing i fits] at success
      replace success := Except.ok.inj success
      subst word
      change i < 2^32 at fits
      right
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show i < 2^64 by omega)]
      exact ⟨by omega, bound, rfl⟩

/-- A miss splits a nondecreasing vector into two strictly separated regions.
The invariant describes the discarded regions, leaving ties in the search
window until a hit terminates the search. -/
private theorem search_partition
    (values : Array RuntimeVal) (needle : RuntimeVal) (base size cut : Nat)
    (bound : base + size ≤ values.size)
    (sorted : ∀ i j, ∀ (hi : i < values.size) (hj : j < values.size),
      i ≤ j → (compareValues values[i] values[j]).isLE)
    (left : ∀ i, ∀ hi : i < values.size, i < base → compareValues values[i] needle = .lt)
    (right : ∀ i, ∀ hi : i < values.size, base + size ≤ i → compareValues needle values[i] = .lt)
    (miss : VectorModel.binarySearchRange (fun probe => cmp (ε := VectorModel.Error) probe needle)
      values base size bound = .ok (.missing cut)) :
    ∀ i, ∀ hi : i < values.size, if i < cut then compareValues values[i] needle = .lt
      else compareValues needle values[i] = .lt := by
  rw [VectorModel.binarySearchRange] at miss
  split at miss
  · have mid : base + size / 2 < values.size := by omega
    simp only [cmp, Bind.bind, Except.bind, Pure.pure, Except.pure] at miss
    cases checked : compareValues values[base + size / 2] needle <;> simp only [checked] at miss
    · refine search_partition values needle (base + size / 2 + 1) (size - (size / 2 + 1))
        cut (by omega) sorted ?_ ?_ miss
      · intro i hi le
        exact Std.TransCmp.lt_of_isLE_of_lt (sorted i _ hi mid (by omega)) checked
      · intro i hi ge
        exact right i hi (by omega)
    · simp at miss
    · refine search_partition values needle base (size / 2) cut (by omega) sorted left ?_ miss
      intro i hi ge
      exact Std.TransCmp.lt_of_lt_of_isLE (Std.OrientedCmp.lt_of_gt checked)
        (sorted _ i mid hi ge)
  · simp only [Except.ok.injEq, VectorModel.SearchResult.missing.injEq] at miss
    intro i hi
    split
    · exact left i hi (by omega)
    · exact right i hi (by omega)
termination_by size
decreasing_by all_goals omega

theorem vecBinarySearch_insertion {values : List RuntimeVal} {needle : RuntimeVal}
    {word : BitVec 64}
    (sorted : values.Pairwise (fun a b => (compareValues a b).isLE))
    (success : vecBinarySearch values needle = .ok word) (miss : word.toNat / 2^32 = 0) :
    word.toNat ≤ values.length ∧ ∀ i, ∀ hi : i < values.length,
      if i < word.toNat then compareValues values[i] needle = .lt
      else compareValues needle values[i] = .lt := by
  rcases vecBinarySearch_spec success with ⟨hit, _⟩ | ⟨_, bound, search⟩
  · omega
  refine ⟨bound, ?_⟩
  have order : ∀ i j, ∀ (hi : i < values.toArray.size) (hj : j < values.toArray.size),
      i ≤ j → (compareValues values.toArray[i] values.toArray[j]).isLE := by
    intro i j hi hj le
    rw [List.getElem_toArray, List.getElem_toArray]
    rcases Nat.eq_or_lt_of_le le with eq | lt
    · subst j
      simp
    · exact sorted.rel_getElem_of_lt (by simpa using hi) (by simpa using hj) lt
  simpa using search_partition values.toArray needle 0 values.length word.toNat (by simp)
    order (by simp) (by simp; omega) search

end SorobanLean.Host.CollectionAbi
