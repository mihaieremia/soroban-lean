import SorobanLean.Host.Bytes

namespace SorobanLean.Host.VectorModel

/-!
Decoded semantics of the Protocol 30 vector operations. Vector lengths are
bounded by `u32` and all writes produce a new value. Object marshalling and
metering belong to the host execution layer.
-/

abbrev Error := Bytes.Error

def new : List α := []
def put (values : List α) (index : Nat) (value : α) : Except Error (List α) :=
  if index < values.length then .ok (values.set index value) else .error .indexBounds
def get (values : List α) (index : Nat) : Except Error α := Bytes.checkedGet values[index]?
def del (values : List α) (index : Nat) : Except Error (List α) :=
  if index < values.length then .ok (values.eraseIdx index) else .error .indexBounds
def len (values : List α) : Except Error Nat := if values.length < 2^32 then .ok values.length else .error .arithDomain
def pushFront (values : List α) (value : α) : Except Error (List α) :=
  if values.length + 1 < 2^32 then .ok (value :: values) else .error .indexBounds
def popFront : List α → Except Error (List α) | [] => .error .indexBounds | _ :: tail => .ok tail
def pushBack (values : List α) (value : α) : Except Error (List α) :=
  if values.length + 1 < 2^32 then .ok (values ++ [value]) else .error .indexBounds
def popBack (values : List α) : Except Error (List α) :=
  if values.isEmpty then .error .indexBounds else .ok values.dropLast
def front (values : List α) : Except Error α := Bytes.checkedGet values.head?
def back (values : List α) : Except Error α := Bytes.checkedGet values.getLast?
def insert (values : List α) (index : Nat) (value : α) : Except Error (List α) :=
  if index ≤ values.length ∧ values.length + 1 < 2^32 then .ok (values.take index ++ value :: values.drop index)
  else .error .indexBounds
def append (left right : List α) : Except Error (List α) :=
  if left.length + right.length < 2^32 then .ok (left ++ right) else .error .arithDomain
def slice (values : List α) (start stop : Nat) : Except Error (List α) :=
  (Bytes.checkSliceBounds values.length start stop).map fun _ => (values.drop start).take (stop - start)

private def scan (compare : α → Except ε Ordering) (index : Nat) :
    List α → Except ε (Option Nat)
  | [] => .ok none
  | value :: tail => do
    if (← compare value) = .eq then return some index
    scan compare (index + 1) tail

def firstIndexOf (compare : α → α → Except ε Ordering) (values : List α) (needle : α) :
    Except ε (Option Nat) := scan (compare needle) 0 values

def lastIndexOf (compare : α → α → Except ε Ordering) (values : List α) (needle : α) :
    Except ε (Option Nat) :=
  (scan (compare needle) 0 values.reverse).map (·.map (values.length - 1 - ·))

inductive SearchResult where
  | found (index : Nat)
  | missing (index : Nat)
  deriving DecidableEq, Repr

def SearchResult.index : SearchResult → Nat
  | .found index | .missing index => index

def SearchResult.foundBit : SearchResult → Nat
  | .found _ => 1
  | .missing _ => 0

/-- The pinned host's pre-Rust-1.82 search exits at the first equal midpoint it visits. -/
def binarySearchRange (compare : α → Except ε Ordering) (values : Array α)
    (base size : Nat) (bound : base + size ≤ values.size) : Except ε SearchResult :=
  if positive : 0 < size then do
    let mid := base + size / 2
    have inBounds : mid < values.size := by omega
    match ← compare values[mid] with
    | .lt => binarySearchRange compare values (mid + 1) (size - (size / 2 + 1)) (by omega)
    | .eq => return .found mid
    | .gt => binarySearchRange compare values base (size / 2) (by omega)
  else .ok (.missing base)
termination_by size
decreasing_by all_goals omega

def binarySearch (compare : α → α → Except ε Ordering) (values : List α) (needle : α) :
    Except ε SearchResult :=
  binarySearchRange (fun probe => compare probe needle) values.toArray 0 values.length (by simp)

def packBinarySearch (result : SearchResult) : Except Error (BitVec 64) :=
  if result.index < 2^32 then
    .ok (BitVec.ofNat 64 (result.index + result.foundBit * 2^32))
  else .error .arithDomain

@[simp] theorem new_length : (@new α).length = 0 := rfl

theorem put_spec {values result : List α} {index : Nat} {value : α}
    (success : put values index value = .ok result) :
    index < values.length ∧ result = values.set index value ∧ result.length = values.length := by
  unfold put at success; split at success <;> try contradiction
  cases success; exact ⟨‹_›, rfl, List.length_set⟩

theorem put_at {values result : List α} {index : Nat} {value : α}
    (success : put values index value = .ok result) (position : Nat) :
    result[position]? = if position = index then some value else values[position]? := by
  obtain ⟨bound, rfl, _⟩ := put_spec success
  by_cases equal : position = index <;>
    first | (subst position; simp [List.getElem?_set_self bound]) | simp [equal, List.getElem?_set_ne (Ne.symm equal)]

theorem put_out_of_bounds (values : List α) (index : Nat) (value : α) (h : values.length ≤ index) :
    put values index value = .error .indexBounds := by simp [put, Nat.not_lt.mpr h]

theorem get_spec (values : List α) (index : Nat) :
    get values index = if h : index < values.length then .ok values[index] else .error .indexBounds :=
  Bytes.checked_get_eq_ite

theorem del_spec {values result : List α} {index : Nat} (success : del values index = .ok result) :
    index < values.length ∧ result.length = values.length - 1 ∧
      ∀ j : Nat, result[j]? = if j < index then values[j]? else values[j + 1]? := by
  unfold del at success; split at success <;> try contradiction
  cases success; exact ⟨‹_›, List.length_eraseIdx_of_lt ‹_›, fun _ => List.getElem?_eraseIdx⟩

theorem del_out_of_bounds (values : List α) (index : Nat) (h : values.length ≤ index) :
    del values index = .error .indexBounds := by simp [del, Nat.not_lt.mpr h]

theorem len_spec (values : List α) (size : Nat) :
    len values = .ok size ↔ values.length < 2^32 ∧ size = values.length := by
  by_cases h : values.length < 2^32 <;> simp [len, h, eq_comm]

theorem push_front_spec (values : List α) (value : α) :
    pushFront values value = if values.length + 1 < 2^32 then .ok (value :: values) else .error .indexBounds := rfl
theorem push_back_spec (values : List α) (value : α) :
    pushBack values value = if values.length + 1 < 2^32 then .ok (values ++ [value]) else .error .indexBounds := rfl
theorem pop_front_spec (values : List α) :
    popFront values = if values = [] then .error .indexBounds else .ok (values.drop 1) := by cases values <;> simp [popFront]
theorem pop_back_spec (values : List α) :
    popBack values = if values = [] then .error .indexBounds else .ok (values.take (values.length - 1)) := by
  cases values <;> simp [popBack, List.dropLast_eq_take]
theorem front_spec (values : List α) : front values = get values 0 := by cases values <;> rfl
theorem back_spec (values : List α) : back values = get values (values.length - 1) := by
  simp [back, get, List.getLast?_eq_getElem?]

theorem insert_spec (values : List α) (index : Nat) (value : α) :
    insert values index value =
      if index ≤ values.length ∧ values.length + 1 < 2^32 then
        .ok (values.take index ++ value :: values.drop index)
      else .error .indexBounds := rfl

theorem append_spec (left right : List α) :
    append left right =
      if left.length + right.length < 2^32 then .ok (left ++ right) else .error .arithDomain := rfl

theorem slice_spec {values result : List α} {start stop : Nat}
    (success : slice values start stop = .ok result) :
    start ≤ stop ∧ stop ≤ values.length ∧ result.length = stop - start := by
  unfold slice at success
  cases hb : Bytes.checkSliceBounds values.length start stop with
  | error _ => simp [hb, Except.map] at success
  | ok u =>
    cases u; simp only [hb, Except.map, Except.ok.injEq] at success; cases success
    obtain ⟨ordered, endBound⟩ := (Bytes.check_slice_bounds_ok_iff _ _ _).mp hb
    exact ⟨ordered, endBound, by simp [Nat.min_eq_left (by omega : stop - start ≤ values.length - start)]⟩

theorem slice_at {values result : List α} {start stop : Nat}
    (success : slice values start stop = .ok result) (position : Nat) :
    result[position]? =
      if position < stop - start then values[start + position]? else none := by
  obtain ⟨ordered, endBound, _⟩ := slice_spec success
  have hb : Bytes.checkSliceBounds values.length start stop = .ok () :=
    (Bytes.check_slice_bounds_ok_iff _ _ _).mpr ⟨ordered, endBound⟩
  simp only [slice, hb, Except.map, Except.ok.injEq] at success
  subst result; simp [List.getElem?_take, List.getElem?_drop]

theorem slice_outside (values : List α) (start stop : Nat)
    (outside : values.length < start ∨ values.length < stop) :
    slice values start stop = .error .indexBounds := by
  simp [slice, Bytes.check_slice_bounds_outside values.length start stop outside, Except.map]

theorem slice_reversed (values : List α) (start stop : Nat)
    (startBound : start ≤ values.length) (reversed : stop < start) :
    slice values start stop = .error .invalidInput := by
  have stopBound := Nat.le_trans (Nat.le_of_lt reversed) startBound
  simp [slice, Bytes.check_slice_bounds_reversed values.length start stop ⟨startBound, stopBound⟩ reversed,
    Except.map]

theorem first_index_of_nil (compare : α → α → Except ε Ordering) (needle : α) :
    firstIndexOf compare [] needle = .ok none := rfl
theorem first_index_of_head (compare : α → α → Except ε Ordering) (needle head : α)
    (tail : List α) (matched : compare needle head = .ok .eq) :
    firstIndexOf compare (head :: tail) needle = .ok (some 0) := by
  simp [firstIndexOf, scan, matched, Bind.bind, Except.bind, Pure.pure, Except.pure]
theorem first_index_of_error (compare : α → α → Except ε Ordering) (needle head : α)
    (tail : List α) (error : ε) (failed : compare needle head = .error error) :
    firstIndexOf compare (head :: tail) needle = .error error := by
  simp [firstIndexOf, scan, failed, Bind.bind, Except.bind]

/-- A total comparison that recognizes equality on these elements suffices for
membership. The ordering between unequal elements is irrelevant. -/
theorem first_index_of_membership {compare : α → α → Except ε Ordering} {values : List α}
    {needle : α} (law : ∀ x ∈ values, ∃ o, compare needle x = .ok o ∧ (o = .eq ↔ needle = x)) :
    ∃ index, firstIndexOf compare values needle = .ok index ∧
      (index.isSome = true ↔ needle ∈ values) := by
  suffices ∀ start, ∃ index, scan (compare needle) start values = .ok index ∧
      (index.isSome = true ↔ needle ∈ values) from this 0
  induction values with
  | nil => exact fun _ => ⟨none, rfl, by simp⟩
  | cons x xs ih =>
    intro start
    obtain ⟨o, tested, matchesEq⟩ := law x (by simp)
    by_cases h : o = .eq
    · exact ⟨some start, by simp [scan, tested, h, Bind.bind, Except.bind, Pure.pure, Except.pure],
        by simp [matchesEq.mp h]⟩
    · obtain ⟨index, raw, found⟩ := ih (fun y hy => law y (List.mem_cons_of_mem _ hy)) (start + 1)
      exact ⟨index, by simp [scan, tested, h, Bind.bind, Except.bind, raw],
        by simpa [mt matchesEq.mpr h] using found⟩

theorem last_index_of_reverse (compare : α → α → Except ε Ordering) (values : List α) (needle : α) :
    lastIndexOf compare values needle =
      (firstIndexOf compare values.reverse needle).map (·.map (values.length - 1 - ·)) := rfl
theorem last_index_of_end (compare : α → α → Except ε Ordering) (needle last : α)
    (before : List α) (matched : compare needle last = .ok .eq) :
    lastIndexOf compare (before ++ [last]) needle = .ok (some before.length) := by
  simp [last_index_of_reverse, first_index_of_head _ _ _ _ matched, Except.map]
theorem last_index_of_error (compare : α → α → Except ε Ordering) (needle last : α)
    (before : List α) (error : ε) (failed : compare needle last = .error error) :
    lastIndexOf compare (before ++ [last]) needle = .error error := by
  simp [last_index_of_reverse, first_index_of_error _ _ _ _ _ failed, Except.map]

theorem binary_search_empty (compare : α → α → Except ε Ordering) (needle : α) :
    binarySearch compare [] needle = .ok (.missing 0) := by simp [binarySearch, binarySearchRange]

/-- The initial midpoint is returned even if there are other matching values. -/
theorem binary_search_midpoint {compare : α → α → Except ε Ordering} {values : List α}
    {needle : α} (nonempty : 0 < values.length)
    (matched : compare (values[values.length / 2]'(by omega)) needle = .ok .eq) :
    binarySearch compare values needle = .ok (.found (values.length / 2)) := by
  unfold binarySearch; rw [binarySearchRange]
  simp [nonempty, matched, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem scan_found (compare : α → Except ε Ordering) (base index : Nat)
    (values : List α) (success : scan compare base values = .ok (some index)) :
    ∃ before value after, values = before ++ value :: after ∧ index = base + before.length ∧
      compare value = .ok .eq ∧
      ∀ other ∈ before, ∃ order, compare other = .ok order ∧ order ≠ .eq := by
  induction values generalizing base with
  | nil => simp [scan] at success
  | cons value tail ih =>
    cases checked : compare value with
    | error _ => simp [scan, checked, Bind.bind, Except.bind] at success
    | ok order =>
      by_cases equal : order = .eq
      · simp [scan, checked, equal, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
        exact ⟨[], value, tail, rfl, by simpa using success.symm, equal ▸ checked, by simp⟩
      · simp [scan, checked, equal, Bind.bind, Except.bind] at success
        obtain ⟨before, chosen, after, splitTail, offset, found, preceding⟩ := ih (base + 1) success
        refine ⟨value :: before, chosen, after, by simp [splitTail], by simp [offset]; omega, found,
          fun other mem => ?_⟩
        rcases List.mem_cons.mp mem with rfl | mem
        · exact ⟨order, checked, equal⟩
        · exact preceding other mem

/-- A successful first-index search finds the first equal element in comparison order. -/
theorem first_index_of_found {compare : α → α → Except ε Ordering} {values : List α}
    {needle : α} {index : Nat} (success : firstIndexOf compare values needle = .ok (some index)) :
    ∃ before value after, values = before ++ value :: after ∧ index = before.length ∧
      compare needle value = .ok .eq ∧
      ∀ other ∈ before, ∃ order, compare needle other = .ok order ∧ order ≠ .eq := by
  simpa only [Nat.zero_add] using scan_found (compare needle) 0 index values success

theorem last_index_of_found {compare : α → α → Except ε Ordering} {values : List α}
    {needle : α} {index : Nat} (success : lastIndexOf compare values needle = .ok (some index)) :
    ∃ before value after, values = before ++ value :: after ∧ index = before.length ∧
      compare needle value = .ok .eq ∧
      ∀ other ∈ after, ∃ order, compare needle other = .ok order ∧ order ≠ .eq := by
  rw [last_index_of_reverse] at success
  cases reversed : firstIndexOf compare values.reverse needle with
  | error _ => simp [reversed, Except.map] at success
  | ok result =>
    cases result with
    | none => simp [reversed, Except.map] at success
    | some offset =>
      have index_eq : values.length - 1 - offset = index := by
        simpa [reversed, Except.map] using success
      obtain ⟨later, value, earlier, shape, offset_eq, equal, preceding⟩ :=
        first_index_of_found reversed
      have original := congrArg List.reverse shape
      simp [List.reverse_append, List.reverse_cons, List.append_assoc] at original
      have length_eq := congrArg List.length shape
      simp at length_eq
      refine ⟨earlier.reverse, value, later.reverse, original, ?_, equal,
        fun other mem => preceding other (List.mem_reverse.mp mem)⟩
      simp only [List.length_reverse]; omega

/-- Under any fallible comparator, a successful search index stays within the searched range. -/
theorem binary_search_range_sound (compare : α → Except ε Ordering) (values : Array α)
    (base size : Nat) (bound : base + size ≤ values.size) {result : SearchResult}
    (success : binarySearchRange compare values base size bound = .ok result) :
    base ≤ result.index ∧ result.index ≤ base + size ∧
    ∀ index, result = .found index →
      ∃ available : index < values.size, index < base + size ∧ compare (values[index]'available) = .ok .eq := by
  rw [binarySearchRange] at success
  split at success
  · rename_i positive
    have inBounds : base + size / 2 < values.size := by omega
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at success
    cases tested : compare values[base + size / 2] with
    | error _ => simp [tested] at success
    | ok order =>
      simp only [tested] at success
      cases order with
      | eq =>
        cases success
        exact ⟨by simp [SearchResult.index], by simp [SearchResult.index]; omega,
          fun i h => by cases h; exact ⟨inBounds, by omega, tested⟩⟩
      | lt | gt =>
        obtain ⟨lo, hi, sound⟩ := binary_search_range_sound _ _ _ _ (by omega) success
        exact ⟨by omega, by omega, fun i h => let ⟨a, s, e⟩ := sound i h; ⟨a, by omega, e⟩⟩
  · cases success
    exact ⟨Nat.le_refl _, Nat.le_add_right _ _, by simp⟩
termination_by size
decreasing_by all_goals omega

theorem binary_search_found {compare : α → α → Except ε Ordering} {values : List α}
    {needle : α} {index : Nat} (success : binarySearch compare values needle = .ok (.found index)) :
    ∃ available : index < values.length, compare (values[index]'available) needle = .ok .eq := by
  obtain ⟨_, _, sound⟩ :=
    binary_search_range_sound (fun probe => compare probe needle) values.toArray 0 values.length (by simp) success
  obtain ⟨_, strictly, equal⟩ := sound index rfl
  exact ⟨by simpa using strictly, by simpa using equal⟩

theorem binary_search_index_bound {compare : α → α → Except ε Ordering} {values : List α}
    {needle : α} {result : SearchResult} (success : binarySearch compare values needle = .ok result) :
    result.index ≤ values.length := by
  simpa using (binary_search_range_sound (fun probe => compare probe needle) values.toArray 0
    values.length (by simp) success).2.1

theorem pack_binary_search_found (index : Nat) (fits : index < 2^32) :
    packBinarySearch (.found index) = .ok (BitVec.ofNat 64 (index + 2^32)) := by
  simp [packBinarySearch, SearchResult.index, SearchResult.foundBit, fits]
theorem pack_binary_search_missing (index : Nat) (fits : index < 2^32) :
    packBinarySearch (.missing index) = .ok (BitVec.ofNat 64 index) := by
  simp [packBinarySearch, SearchResult.index, SearchResult.foundBit, fits]
theorem pack_binary_search_overflow (result : SearchResult) (overflow : 2^32 ≤ result.index) :
    packBinarySearch result = .error .arithDomain := by simp [packBinarySearch, Nat.not_lt.mpr overflow]

end SorobanLean.Host.VectorModel
