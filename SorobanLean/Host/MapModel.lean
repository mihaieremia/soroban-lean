import SorobanLean.Host.VectorModel

namespace SorobanLean.Host.MapModel

/-!
Decoded semantics for the Protocol 30 ordered-map imports. Maps retain entries
in strictly increasing key order. Construction and mutation run the host's
adjacent-key validation, and lookup uses the same binary search as the host.
The comparison callback can fail. Object marshalling and charges outside that
callback belong to the host execution layer.
-/

inductive Error (ε : Type u) where
  | comparison (error : ε)
  | missingValue
  | indexBounds
  | invalidInput
  | internalError
  | arithDomain
  deriving DecidableEq, Repr

abbrev Entries (κ : Type u) (ν : Type v) := List (κ × ν)

abbrev KeyCompare (κ : Type u) (ε : Type v) := κ → κ → Except ε Ordering

abbrev KeyLt (cmp : KeyCompare κ ε) (a b : κ × ν) : Prop :=
  cmp a.1 b.1 = .ok .lt

def new : Entries κ ν := []

/-- The native construction check visits adjacent keys from left to right. -/
def validateOrder (cmp : KeyCompare κ ε) : Entries κ ν → Except (Error ε) Unit
  | [] | [_] => .ok ()
  | first :: second :: rest =>
    match cmp first.1 second.1 with
    | .error error => .error (.comparison error)
    | .ok .lt => validateOrder cmp (second :: rest)
    | .ok _ => .error .invalidInput

/-- Adjacent strict order, which entails pairwise strict order for a transitive comparator. -/
def AdjacentSorted (cmp : KeyCompare κ ε) : Entries κ ν → Prop
  | [] | [_] => True
  | first :: second :: rest => KeyLt cmp first second ∧ AdjacentSorted cmp (second :: rest)

def fromSorted (cmp : KeyCompare κ ε) (entries : Entries κ ν) : Except (Error ε) (Entries κ ν) :=
  if entries.length < 2^32 then (validateOrder cmp entries).map fun _ => entries
  else .error .indexBounds

def find (cmp : KeyCompare κ ε) (entries : Entries κ ν) (key : κ) :
    Except (Error ε) VectorModel.SearchResult :=
  (VectorModel.binarySearchRange (fun entry => cmp entry.1 key) entries.toArray 0
    entries.length (by simp)).mapError Error.comparison

def put (cmp : KeyCompare κ ε) (entries : Entries κ ν) (key : κ) (value : ν) :
    Except (Error ε) (Entries κ ν) := do
  match ← find cmp entries key with
  | .found index =>
    fromSorted cmp (entries.take index ++ (key, value) :: entries.drop (index + 1))
  | .missing index =>
    fromSorted cmp (entries.take index ++ (key, value) :: entries.drop index)

def get (cmp : KeyCompare κ ε) (entries : Entries κ ν) (key : κ) : Except (Error ε) ν := do
  match ← find cmp entries key with
  | .found index =>
    match entries[index]? with
    | some (_, value) => .ok value
    | none => .error .internalError
  | .missing _ => .error .missingValue

def del (cmp : KeyCompare κ ε) (entries : Entries κ ν) (key : κ) :
    Except (Error ε) (Entries κ ν) := do
  match ← find cmp entries key with
  | .found index => fromSorted cmp (entries.take index ++ entries.drop (index + 1))
  | .missing _ => .error .missingValue

def len (entries : Entries κ ν) : Except (Error ε) Nat :=
  if entries.length < 2^32 then .ok entries.length else .error .arithDomain

def has (cmp : KeyCompare κ ε) (entries : Entries κ ν) (key : κ) : Except (Error ε) Bool :=
  (find cmp entries key).map fun
    | .found _ => true
    | .missing _ => false

def keyByPos (entries : Entries κ ν) (index : Nat) : Except (Error ε) κ :=
  match entries[index]? with
  | some (key, _) => .ok key
  | none => .error .indexBounds

def valByPos (entries : Entries κ ν) (index : Nat) : Except (Error ε) ν :=
  match entries[index]? with
  | some (_, value) => .ok value
  | none => .error .indexBounds

def keys (entries : Entries κ ν) : List κ := entries.map Prod.fst

def values (entries : Entries κ ν) : List ν := entries.map Prod.snd

@[simp] theorem new_length : (@new κ ν).length = 0 := rfl

theorem validate_order_spec (cmp : KeyCompare κ ε) :
    ∀ entries : Entries κ ν, validateOrder cmp entries = .ok () ↔ AdjacentSorted cmp entries
  | [] | [_] => by simp [validateOrder, AdjacentSorted]
  | first :: second :: rest => by
    have tail := validate_order_spec cmp (second :: rest)
    cases check : cmp first.1 second.1 with
    | error err => simp [validateOrder, AdjacentSorted, KeyLt, check]
    | ok order =>
      cases order <;> simp [validateOrder, AdjacentSorted, KeyLt, check, tail]

theorem adjacent_sorted_pairwise {cmp : KeyCompare κ ε}
    (transitive : ∀ a b c, cmp a b = .ok .lt → cmp b c = .ok .lt → cmp a c = .ok .lt) :
    ∀ entries : Entries κ ν, AdjacentSorted cmp entries → entries.Pairwise (KeyLt cmp)
  | [] | [_] => by simp
  | first :: second :: rest => by
    intro valid
    have tail := adjacent_sorted_pairwise transitive (second :: rest) valid.2
    apply List.Pairwise.cons _ tail
    intro entry mem
    rcases List.mem_cons.mp mem with equal | later
    · subst entry
      exact valid.1
    · exact transitive first.1 second.1 entry.1 valid.1 ((List.pairwise_cons.mp tail).1 entry later)

theorem from_sorted_spec (cmp : KeyCompare κ ε) (entries result : Entries κ ν) :
    fromSorted cmp entries = .ok result ↔
      entries.length < 2^32 ∧ AdjacentSorted cmp entries ∧ result = entries := by
  by_cases fits : entries.length < 2^32
  · rw [fromSorted, ite_eq_left fits]
    have ordered := validate_order_spec cmp entries
    cases status : validateOrder cmp entries <;> simp_all [Except.map, eq_comm]
  · simp [fromSorted, fits]

theorem from_sorted_overflow (cmp : KeyCompare κ ε) (entries : Entries κ ν)
    (overflow : 2^32 ≤ entries.length) :
    fromSorted cmp entries = .error .indexBounds := by
  simp [fromSorted, Nat.not_lt.mpr overflow]

theorem find_success {cmp : KeyCompare κ ε} {entries : Entries κ ν} {key : κ}
    {result : VectorModel.SearchResult} (found : find cmp entries key = .ok result) :
    VectorModel.binarySearchRange (fun entry => cmp entry.1 key) entries.toArray 0
      entries.length (by simp) = .ok result := by
  unfold find at found
  generalize searchEq : VectorModel.binarySearchRange (fun entry => cmp entry.1 key)
    entries.toArray 0 entries.length (by simp) = search at found
  cases search <;> simp_all [Except.mapError]

theorem find_index_bound {cmp : KeyCompare κ ε} {entries : Entries κ ν} {key : κ}
    {result : VectorModel.SearchResult} (found : find cmp entries key = .ok result) :
    result.index ≤ entries.length := by
  simpa using (VectorModel.binary_search_range_sound
    (fun entry => cmp entry.1 key) entries.toArray 0 entries.length (by simp) (find_success found)).2.1

theorem find_equal_key {cmp : KeyCompare κ ε} {entries : Entries κ ν} {key : κ}
    {index : Nat} (found : find cmp entries key = .ok (.found index)) :
    ∃ available : index < entries.length, cmp (entries[index]'available).1 key = .ok .eq := by
  obtain ⟨_, _, sound⟩ := VectorModel.binary_search_range_sound
    (fun entry => cmp entry.1 key) entries.toArray 0 entries.length (by simp) (find_success found)
  obtain ⟨_, strictly, equal⟩ := sound index rfl
  exact ⟨by simpa using strictly, by simpa using equal⟩

theorem get_found {cmp : KeyCompare κ ε} {entries : Entries κ ν} {key : κ} {index : Nat}
    (found : find cmp entries key = .ok (.found index)) :
    ∃ available : index < entries.length, get cmp entries key = .ok (entries[index]'available).2 := by
  obtain ⟨available, _⟩ := find_equal_key found
  exact ⟨available, by simp [get, found, Bind.bind, Except.bind, getElem?_pos, available]⟩

theorem get_missing {cmp : KeyCompare κ ε} {entries : Entries κ ν} {key : κ} {index : Nat}
    (absent : find cmp entries key = .ok (.missing index)) :
    get cmp entries key = .error .missingValue := by
  simp [get, absent, Bind.bind, Except.bind]

theorem del_missing {cmp : KeyCompare κ ε} {entries : Entries κ ν} {key : κ} {index : Nat}
    (absent : find cmp entries key = .ok (.missing index)) :
    del cmp entries key = .error .missingValue := by
  simp [del, absent, Bind.bind, Except.bind]

theorem has_found {cmp : KeyCompare κ ε} {entries : Entries κ ν} {key : κ} {index : Nat}
    (found : find cmp entries key = .ok (.found index)) :
    has cmp entries key = .ok true := by
  simp [has, found, Except.map]

theorem has_missing {cmp : KeyCompare κ ε} {entries : Entries κ ν} {key : κ} {index : Nat}
    (absent : find cmp entries key = .ok (.missing index)) :
    has cmp entries key = .ok false := by
  simp [has, absent, Except.map]

theorem len_spec (entries : Entries κ ν) (length : Nat) :
    (len entries : Except (Error ε) Nat) = .ok length ↔
      entries.length < 2^32 ∧ length = entries.length := by
  by_cases fits : entries.length < 2^32 <;> simp [len, fits, eq_comm]

theorem key_by_pos_spec (entries : Entries κ ν) (index : Nat) :
    (keyByPos entries index : Except (Error ε) κ) =
      if available : index < entries.length then .ok (entries[index]'available).1
      else .error .indexBounds := by
  by_cases available : index < entries.length <;>
    simp [keyByPos, available, getElem?_pos, getElem?_neg]

theorem val_by_pos_spec (entries : Entries κ ν) (index : Nat) :
    (valByPos entries index : Except (Error ε) ν) =
      if available : index < entries.length then .ok (entries[index]'available).2
      else .error .indexBounds := by
  by_cases available : index < entries.length <;>
    simp [valByPos, available, getElem?_pos, getElem?_neg]

@[simp] theorem keys_length (entries : Entries κ ν) :
    (keys entries).length = entries.length := by simp [keys]

@[simp] theorem values_length (entries : Entries κ ν) :
    (values entries).length = entries.length := by simp [values]

theorem keys_at (entries : Entries κ ν) (index : Nat) :
    (keys entries)[index]? = entries[index]?.map Prod.fst := by simp [keys]

theorem values_at (entries : Entries κ ν) (index : Nat) :
    (values entries)[index]? = entries[index]?.map Prod.snd := by simp [values]

theorem keys_values_zip (entries : Entries κ ν) :
    (keys entries).zip (values entries) = entries := by
  induction entries with
  | nil => rfl
  | cons entry rest ih =>
    rcases entry with ⟨key, value⟩
    simp [keys, values] at *
    exact ih

theorem put_replaces {cmp : KeyCompare κ ε} {entries result : Entries κ ν}
    {key : κ} {value : ν} {index : Nat} (found : find cmp entries key = .ok (.found index))
    (updated : put cmp entries key value = .ok result) :
    index < entries.length ∧ result = entries.set index (key, value) ∧
      AdjacentSorted cmp result := by
  obtain ⟨available, _⟩ := find_equal_key found
  simp only [put, found, Bind.bind, Except.bind] at updated
  obtain ⟨_, ordered, rfl⟩ := (from_sorted_spec _ _ _).mp updated
  refine ⟨available, ?_, ordered⟩
  rw [List.set_eq_take_append_cons_drop, ite_eq_left available]

theorem put_inserts {cmp : KeyCompare κ ε} {entries result : Entries κ ν}
    {key : κ} {value : ν} {index : Nat} (absent : find cmp entries key = .ok (.missing index))
    (updated : put cmp entries key value = .ok result) :
    index ≤ entries.length ∧ result = entries.take index ++ (key, value) :: entries.drop index ∧
      result.length = entries.length + 1 ∧ AdjacentSorted cmp result := by
  have within : index ≤ entries.length := find_index_bound absent
  simp only [put, absent, Bind.bind, Except.bind] at updated
  obtain ⟨_, ordered, rfl⟩ := (from_sorted_spec _ _ _).mp updated
  refine ⟨within, rfl, ?_, ordered⟩
  simp only [List.length_append, List.length_take, List.length_cons, List.length_drop,
    Nat.min_eq_left within]
  omega

theorem put_preserves_order {cmp : KeyCompare κ ε} {entries result : Entries κ ν}
    {key : κ} {value : ν} (updated : put cmp entries key value = .ok result) :
    result.length < 2^32 ∧ AdjacentSorted cmp result ∧ (key, value) ∈ result := by
  cases step : find cmp entries key with
  | error error => simp [put, step, Bind.bind, Except.bind] at updated
  | ok choice =>
    cases choice <;>
      simp only [put, step, Bind.bind, Except.bind] at updated <;>
      obtain ⟨fits, ordered, rfl⟩ := (from_sorted_spec _ _ _).mp updated <;>
      exact ⟨fits, ordered, by simp⟩

theorem del_removes {cmp : KeyCompare κ ε} {entries result : Entries κ ν}
    {key : κ} {index : Nat} (found : find cmp entries key = .ok (.found index))
    (updated : del cmp entries key = .ok result) :
    index < entries.length ∧ result = entries.eraseIdx index ∧
      result.length + 1 = entries.length ∧ AdjacentSorted cmp result := by
  obtain ⟨available, _⟩ := find_equal_key found
  simp only [del, found, Bind.bind, Except.bind] at updated
  obtain ⟨_, ordered, rfl⟩ := (from_sorted_spec _ _ _).mp updated
  refine ⟨available, (List.eraseIdx_eq_take_drop_succ entries index).symm, ?_, ordered⟩
  simp only [List.length_append, List.length_take, List.length_drop,
    Nat.min_eq_left (Nat.le_of_lt available)]
  omega

private theorem search_range_at
    (cmp : α → Except ε Ordering) (values : Array α) (base size index : Nat)
    (bound : base + size ≤ values.size) (within : base ≤ index ∧ index < base + size)
    (ordered : ∀ i (hasIndex : i < values.size), cmp (values[i]'hasIndex) = .ok (compare i index)) :
    VectorModel.binarySearchRange cmp values base size bound = .ok (.found index) := by
  have positive : 0 < size := by omega
  rw [VectorModel.binarySearchRange, dite_eq_left positive]
  let mid := base + size / 2
  have existsMid : mid < values.size := by dsimp [mid]; omega
  have tested := ordered mid existsMid
  change (cmp (values[mid]'existsMid)).bind (fun order =>
    match order with
    | .lt => VectorModel.binarySearchRange cmp values (mid + 1) (size - (size / 2 + 1))
        (by dsimp [mid]; omega)
    | .eq => .ok (.found mid)
    | .gt => VectorModel.binarySearchRange cmp values base (size / 2) (by omega)) = _
  by_cases lower : mid < index
  · rw [Nat.compare_eq_lt.mpr lower] at tested
    simp only [Except.bind, tested]
    exact search_range_at cmp values (mid + 1) (size - (size / 2 + 1)) index
      (by dsimp [mid]; omega) (by dsimp [mid] at *; omega) ordered
  · by_cases upper : index < mid
    · rw [Nat.compare_eq_gt.mpr upper] at tested
      simp only [Except.bind, tested]
      exact search_range_at cmp values base (size / 2) index (by omega)
        (by dsimp [mid] at upper; omega) ordered
    · have equal : mid = index := by omega
      simp only [Nat.compare_eq_eq.mpr equal, tested, Except.bind]
      rw [equal]
termination_by size
decreasing_by all_goals omega

/-- Searching a key at a known sorted position returns that position, even with a fallible comparator. -/
theorem find_at_key {cmp : KeyCompare κ ε} {entries : Entries κ ν} {index : Nat}
    (sorted : entries.Pairwise (KeyLt cmp)) (available : index < entries.length)
    (reflexive : ∀ key, cmp key key = .ok .eq)
    (reverse : ∀ a b, cmp a b = .ok .lt → cmp b a = .ok .gt) :
    find cmp entries (entries[index]'available).1 = .ok (.found index) := by
  unfold find
  rw [search_range_at _ _ _ _ index (by simp) ⟨by omega, by simpa using available⟩]
  · rfl
  · intro i h
    have bound : i < entries.length := by simpa using h
    change cmp (entries.toArray[i]'h).1 (entries[index]'available).1 = .ok (compare i index)
    rw [List.getElem_toArray]
    by_cases before : i < index
    · rw [Nat.compare_eq_lt.mpr before]
      exact sorted.rel_getElem_of_lt bound available before
    · by_cases after : index < i
      · rw [Nat.compare_eq_gt.mpr after]
        exact reverse _ _ (sorted.rel_getElem_of_lt available bound after)
      · have equal : i = index := by omega
        subst i
        simp [reflexive]

theorem get_by_ordered_pos {cmp : KeyCompare κ ε} {entries : Entries κ ν} {index : Nat}
    (sorted : entries.Pairwise (KeyLt cmp)) (available : index < entries.length)
    (reflexive : ∀ key, cmp key key = .ok .eq)
    (reverse : ∀ a b, cmp a b = .ok .lt → cmp b a = .ok .gt) :
    get cmp entries (entries[index]'available).1 = .ok (entries[index]'available).2 := by
  obtain ⟨_, found⟩ := get_found (find_at_key sorted available reflexive reverse)
  exact found

theorem get_put_same {cmp : KeyCompare κ ε} {entries result : Entries κ ν} {key : κ} {value : ν}
    (transitive : ∀ a b c, cmp a b = .ok .lt → cmp b c = .ok .lt → cmp a c = .ok .lt)
    (reflexive : ∀ key, cmp key key = .ok .eq)
    (reverse : ∀ a b, cmp a b = .ok .lt → cmp b a = .ok .gt)
    (updated : put cmp entries key value = .ok result) :
    get cmp result key = .ok value := by
  obtain ⟨_, sorted, mem⟩ := put_preserves_order updated
  obtain ⟨index, available, atIndex⟩ := List.mem_iff_getElem.mp mem
  have found := get_by_ordered_pos (adjacent_sorted_pairwise transitive _ sorted)
    available reflexive reverse
  simpa only [atIndex] using found

theorem ordered_keys_distinct {cmp : KeyCompare κ ε} {entries : Entries κ ν}
    (sorted : entries.Pairwise (KeyLt cmp))
    (reflexive : ∀ key, cmp key key = .ok .eq) : (keys entries).Nodup := by
  rw [List.nodup_iff_pairwise_ne, keys, List.pairwise_map]
  refine sorted.imp fun {a b} lt equal => ?_
  dsimp [KeyLt] at lt
  rw [equal, reflexive] at lt
  simp at lt

theorem has_iff_lookup {cmp : KeyCompare κ ε} {entries : Entries κ ν} {key : κ} :
    has cmp entries key = .ok true ↔ ∃ value, get cmp entries key = .ok value := by
  cases status : find cmp entries key with
  | error error => simp [has, get, status, Except.map, Bind.bind, Except.bind]
  | ok result =>
    cases result with
    | found index =>
      obtain ⟨_, read⟩ := get_found status
      simp [has, status, Except.map, read]
    | missing index => simp [has, status, Except.map, get_missing status]

theorem del_key_absent {cmp : KeyCompare κ ε} {entries result : Entries κ ν} {key : κ}
    (sorted : entries.Pairwise (KeyLt cmp)) (reflexive : ∀ key, cmp key key = .ok .eq)
    (reflects : ∀ a b, cmp a b = .ok .eq → a = b)
    (updated : del cmp entries key = .ok result) :
    ∀ entry ∈ result, entry.1 ≠ key := by
  cases search : find cmp entries key with
  | error error => simp [del, search, Bind.bind, Except.bind] at updated
  | ok position =>
    cases position with
    | missing index => simp [del_missing search] at updated
    | found removed =>
      obtain ⟨available, orderEq⟩ := find_equal_key search
      have removedKey := reflects _ _ orderEq
      obtain ⟨_, rfl, _, _⟩ := del_removes search updated
      intro entry mem
      obtain ⟨position, bound, atIndex⟩ := List.mem_iff_getElem.mp mem
      have capacity : position + 1 < entries.length := by
        rw [List.length_eraseIdx_of_lt available] at bound
        omega
      by_cases earlier : position < removed
      · rw [List.getElem_eraseIdx_of_lt bound earlier] at atIndex
        have before := sorted.rel_getElem_of_lt (by omega) available earlier
        dsimp [KeyLt] at before
        rw [atIndex, removedKey] at before
        intro same
        rw [same, reflexive] at before
        simp at before
      · rw [List.getElem_eraseIdx_of_ge bound (Nat.le_of_not_gt earlier)] at atIndex
        have after := sorted.rel_getElem_of_lt available capacity (by omega)
        dsimp [KeyLt] at after
        rw [atIndex, removedKey] at after
        intro same
        rw [same, reflexive] at after
        simp at after

end SorobanLean.Host.MapModel
