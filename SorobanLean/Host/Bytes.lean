import Std

namespace SorobanLean.Host.Bytes

inductive Error where
  | indexBounds
  | invalidInput
  | arithDomain
  deriving DecidableEq, Repr

def checkedGet (entry : Option α) : Except Error α :=
  entry.elim (.error .indexBounds) .ok

def checkSliceBounds (len start stop : Nat) : Except Error Unit :=
  if start ≤ len ∧ stop ≤ len then
    if start ≤ stop then .ok () else .error .invalidInput
  else .error .indexBounds

def new : ByteArray := ⟨#[]⟩

def get (bytes : ByteArray) (index : Nat) : Except Error Nat :=
  (checkedGet bytes.data[index]?).map UInt8.toNat

def len (bytes : ByteArray) : Except Error Nat :=
  if bytes.size < 2 ^ 32 then .ok bytes.size else .error .arithDomain

def put (bytes : ByteArray) (index value : Nat) : Except Error ByteArray :=
  if value ≥ 256 then .error .arithDomain
  else if index < bytes.size then .ok ⟨bytes.data.setIfInBounds index (UInt8.ofNat value)⟩
  else .error .indexBounds

def del (bytes : ByteArray) (index : Nat) : Except Error ByteArray :=
  if bound : index < bytes.size then .ok ⟨bytes.data.eraseIdx index bound⟩
  else .error .indexBounds

def push (bytes : ByteArray) (value : Nat) : Except Error ByteArray :=
  if value < 256 ∧ bytes.size + 1 < 2 ^ 32 then .ok ⟨bytes.data.push (UInt8.ofNat value)⟩
  else .error .arithDomain

def pop (bytes : ByteArray) : Except Error ByteArray :=
  if bytes.size = 0 then .error .indexBounds else .ok ⟨bytes.data.pop⟩

def front (bytes : ByteArray) : Except Error Nat := get bytes 0

def back (bytes : ByteArray) : Except Error Nat := get bytes (bytes.size - 1)

def insert (bytes : ByteArray) (index value : Nat) : Except Error ByteArray :=
  if value ≥ 256 then .error .arithDomain
  else if bound : index ≤ bytes.size then
    if bytes.size + 1 < 2 ^ 32 then .ok ⟨bytes.data.insertIdx index (UInt8.ofNat value) bound⟩
    else .error .arithDomain
  else .error .indexBounds

def append (left right : ByteArray) : Except Error ByteArray :=
  if left.size + right.size < 2 ^ 32 then .ok ⟨left.data ++ right.data⟩
  else .error .arithDomain

def slice (bytes : ByteArray) (start stop : Nat) : Except Error ByteArray :=
  (checkSliceBounds bytes.size start stop).map fun _ => ⟨bytes.data.extract start stop⟩

@[simp] theorem new_size : Bytes.new.size = 0 := rfl

theorem checked_get_eq_ite {xs : List α} {index : Nat} :
    checkedGet xs[index]? = if h : index < xs.length then .ok xs[index] else .error .indexBounds := by
  by_cases h : index < xs.length <;> simp [checkedGet, h, getElem?_pos, getElem?_neg]

theorem check_slice_bounds_ok_iff (len start stop : Nat) :
    checkSliceBounds len start stop = .ok () ↔ start ≤ stop ∧ stop ≤ len := by
  by_cases h1 : start ≤ len ∧ stop ≤ len <;> by_cases h2 : start ≤ stop <;>
    simp [checkSliceBounds, h1, h2] <;> omega

theorem check_slice_bounds_outside (len start stop : Nat) (h : len < start ∨ len < stop) :
    checkSliceBounds len start stop = .error .indexBounds := by
  rcases h with h | h <;> simp [checkSliceBounds, Nat.not_le.mpr h]

theorem check_slice_bounds_reversed (len start stop : Nat)
    (hbounds : start ≤ len ∧ stop ≤ len) (hrev : stop < start) :
    checkSliceBounds len start stop = .error .invalidInput := by
  simp [checkSliceBounds, hbounds, Nat.not_le.mpr hrev]

theorem get_spec (bytes : ByteArray) (index : Nat) :
    get bytes index =
      if h : index < bytes.size then .ok bytes.data[index].toNat else .error .indexBounds := by
  by_cases h : index < bytes.size <;> simp [get, checkedGet, h, getElem?_pos, getElem?_neg, Except.map]

theorem len_spec (bytes : ByteArray) (value : Nat) :
    len bytes = .ok value ↔ bytes.size < 2 ^ 32 ∧ value = bytes.size := by
  by_cases h : bytes.size < 2 ^ 32 <;> simp [len, h, eq_comm]

theorem put_spec {bytes result : ByteArray} {index value : Nat}
    (success : put bytes index value = .ok result) :
    value < 256 ∧ index < bytes.size ∧ result.size = bytes.size ∧
      ∀ j : Nat, result.data[j]? =
        if j = index then some (UInt8.ofNat value) else bytes.data[j]? := by
  unfold put at success; repeat (split at success <;> try contradiction)
  cases success
  refine ⟨by omega, ‹_›, Array.size_setIfInBounds, fun j => ?_⟩
  by_cases hj : j = index
  · subst j; simp [Array.getElem?_setIfInBounds_self_of_lt ‹_›]
  · simpa [hj] using Array.getElem?_setIfInBounds_ne (Ne.symm hj) (a := UInt8.ofNat value)

theorem del_spec {bytes result : ByteArray} {index : Nat}
    (success : del bytes index = .ok result) :
    index < bytes.size ∧ result.size = bytes.size - 1 ∧
      ∀ j : Nat, result.data[j]? = if j < index then bytes.data[j]? else bytes.data[j + 1]? := by
  unfold del at success; split at success <;> try contradiction
  cases success; exact ⟨‹_›, Array.size_eraseIdx _ _, fun _ => Array.getElem?_eraseIdx ‹_›⟩

theorem push_spec {bytes result : ByteArray} {value : Nat}
    (success : push bytes value = .ok result) :
    value < 256 ∧ result.size = bytes.size + 1 ∧ result.size < 2 ^ 32 ∧
      ∀ j : Nat, result.data[j]? =
        if j = bytes.size then some (UInt8.ofNat value) else bytes.data[j]? := by
  unfold push at success; split at success <;> try contradiction
  cases success
  exact ⟨‹_ ∧ _›.1, Array.size_push _, by simpa only [ByteArray.size, Array.size_push] using ‹_ ∧ _›.2,
    fun _ => Array.getElem?_push⟩

theorem pop_spec {bytes result : ByteArray} (success : pop bytes = .ok result) :
    0 < bytes.size ∧ result.size = bytes.size - 1 ∧
      ∀ j : Nat, j < result.size → result.data[j]? = bytes.data[j]? := by
  unfold pop at success; split at success <;> try contradiction
  cases success
  exact ⟨by omega, Array.size_pop, fun j bound => by
    have h : j < bytes.data.size - 1 := by simpa only [ByteArray.size, Array.size_pop] using bound
    simp only [Array.getElem?_pop, ite_eq_left h]⟩

theorem front_spec (bytes : ByteArray) :
    front bytes = if h : 0 < bytes.size then .ok bytes.data[0].toNat else .error .indexBounds :=
  get_spec bytes 0

theorem back_spec (bytes : ByteArray) :
    back bytes =
      if h : 0 < bytes.size then
        .ok (bytes.data[bytes.size - 1]'(by change bytes.size - 1 < bytes.size; omega)).toNat
      else .error .indexBounds := by
  rw [back, get_spec]; split <;> simp_all [show 0 < bytes.size ↔ bytes.size - 1 < bytes.size by omega]

theorem insert_spec {bytes result : ByteArray} {index value : Nat}
    (success : insert bytes index value = .ok result) :
    value < 256 ∧ index ≤ bytes.size ∧ result.size = bytes.size + 1 ∧ result.size < 2 ^ 32 ∧
      ∀ j : Nat, result.data[j]? =
        if j < index then bytes.data[j]?
        else if j = index then some (UInt8.ofNat value) else bytes.data[j - 1]? := by
  unfold insert at success; repeat (split at success <;> try contradiction)
  cases success
  refine ⟨by omega, ‹_›, Array.size_insertIdx ‹_›,
    by simpa only [ByteArray.size, Array.size_insertIdx ‹_›] using ‹_ < 2 ^ 32›, fun j => ?_⟩
  rw [Array.getElem?_insertIdx ‹_›]; by_cases equal : j = index <;> simp [equal, ‹index ≤ bytes.size›]

theorem append_spec {left right result : ByteArray} (success : append left right = .ok result) :
    result.size = left.size + right.size ∧ result.size < 2 ^ 32 ∧
      ∀ j : Nat, result.data[j]? = if j < left.size then left.data[j]? else right.data[j - left.size]? := by
  unfold append at success; split at success <;> try contradiction
  cases success
  exact ⟨Array.size_append, by simpa only [ByteArray.size, Array.size_append] using ‹_ < 2 ^ 32›,
    fun _ => Array.getElem?_append⟩

theorem slice_spec {bytes result : ByteArray} {start stop : Nat}
    (success : slice bytes start stop = .ok result) :
    start ≤ stop ∧ stop ≤ bytes.size ∧ result.size = stop - start ∧
      ∀ j : Nat, j < result.size → result.data[j]? = bytes.data[start + j]? := by
  unfold slice at success
  cases hb : checkSliceBounds bytes.size start stop with
  | error _ => simp [hb, Except.map] at success
  | ok u =>
    cases u; simp only [hb, Except.map, Except.ok.injEq] at success; cases success
    obtain ⟨order, bound⟩ := (check_slice_bounds_ok_iff _ _ _).mp hb
    refine ⟨order, bound, Array.size_extract_of_le bound, fun j hj => ?_⟩
    have h : j < min stop bytes.data.size - start := by simpa only [ByteArray.size, Array.size_extract] using hj
    simp only [Array.getElem?_extract, ite_eq_left h]

theorem len_overflow (bytes : ByteArray) (overflow : 2 ^ 32 ≤ bytes.size) :
    len bytes = .error .arithDomain := by simp [len, Nat.not_lt.mpr overflow]
theorem put_bad_byte (bytes : ByteArray) (index value : Nat) (badByte : 256 ≤ value) :
    put bytes index value = .error .arithDomain := by simp [put, badByte]
theorem put_out_of_bounds (bytes : ByteArray) (index value : Nat)
    (goodByte : value < 256) (outOfBounds : bytes.size ≤ index) :
    put bytes index value = .error .indexBounds := by
  simp [put, Nat.not_le.mpr goodByte, Nat.not_lt.mpr outOfBounds]
theorem del_out_of_bounds (bytes : ByteArray) (index : Nat) (outOfBounds : bytes.size ≤ index) :
    del bytes index = .error .indexBounds := by simp [del, Nat.not_lt.mpr outOfBounds]
theorem push_arith_domain (bytes : ByteArray) (value : Nat)
    (invalid : 256 ≤ value ∨ 2 ^ 32 ≤ bytes.size + 1) : push bytes value = .error .arithDomain := by
  rcases invalid with h | h <;> simp [push, Nat.not_lt.mpr h]
theorem pop_empty (bytes : ByteArray) (empty : bytes.size = 0) :
    pop bytes = .error .indexBounds := by simp [pop, empty]
theorem insert_bad_byte (bytes : ByteArray) (index value : Nat) (badByte : 256 ≤ value) :
    insert bytes index value = .error .arithDomain := by simp [insert, badByte]
theorem insert_out_of_bounds (bytes : ByteArray) (index value : Nat)
    (goodByte : value < 256) (outOfBounds : bytes.size < index) :
    insert bytes index value = .error .indexBounds := by
  simp [insert, Nat.not_le.mpr goodByte, Nat.not_le.mpr outOfBounds]
theorem insert_overflow (bytes : ByteArray) (index value : Nat) (goodByte : value < 256)
    (inBounds : index ≤ bytes.size) (overflow : 2 ^ 32 ≤ bytes.size + 1) :
    insert bytes index value = .error .arithDomain := by
  simp [insert, Nat.not_le.mpr goodByte, inBounds, Nat.not_lt.mpr overflow]
theorem append_overflow (left right : ByteArray) (overflow : 2 ^ 32 ≤ left.size + right.size) :
    append left right = .error .arithDomain := by simp [append, Nat.not_lt.mpr overflow]
theorem slice_out_of_bounds (bytes : ByteArray) (start stop : Nat)
    (outOfBounds : bytes.size < start ∨ bytes.size < stop) :
    slice bytes start stop = .error .indexBounds := by
  simp [slice, check_slice_bounds_outside bytes.size start stop outOfBounds, Except.map]
theorem slice_reversed (bytes : ByteArray) (start stop : Nat)
    (bounds : start ≤ bytes.size ∧ stop ≤ bytes.size) (reversed : stop < start) :
    slice bytes start stop = .error .invalidInput := by
  simp [slice, check_slice_bounds_reversed bytes.size start stop bounds reversed, Except.map]

/-- Replacing a range may extend the byte array and fill any gap with zeros. -/
def replace (bytes : ByteArray) (pos : Nat) (slice : ByteArray) : ByteArray :=
  ⟨bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) 0 ++
    slice.data ++ bytes.data.extract (pos + slice.size) bytes.size⟩

theorem replace_size (bytes : ByteArray) (pos : Nat) (slice : ByteArray) :
    (replace bytes pos slice).size = max bytes.size (pos + slice.size) := by
  simp only [replace, ByteArray.size, Array.size_append, Array.size_extract, Array.size_replicate,
    Nat.sub_zero, Nat.min_self]
  omega

private theorem padded_prefix_size (bytes : ByteArray) (pos : Nat) :
    (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8)).size = pos := by
  simp only [Array.size_append, Array.size_extract, Array.size_replicate, Nat.sub_zero,
    ByteArray.size_data]; omega

private theorem padded_and_slice_size (bytes slice : ByteArray) (pos : Nat) :
    (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8) ++ slice.data).size =
      pos + slice.size := by
  rw [Array.size_append, padded_prefix_size, ByteArray.size_data]

theorem replace_prefix (bytes slice : ByteArray) {pos i : Nat}
    (inside : i < pos) (stored : i < bytes.size) :
    (replace bytes pos slice).data[i]? = bytes.data[i]? := by
  have lr : i < (bytes.data.extract 0 pos).size := by simp [Array.size_extract]; omega
  have h1 : i < (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8)).size := by
    rw [padded_prefix_size]; exact inside
  have h2 : i < (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8) ++
      slice.data).size := by rw [padded_and_slice_size]; omega
  rw [replace]
  simp only [Array.getElem?_append_left h2, Array.getElem?_append_left h1,
    Array.getElem?_append_left lr, Array.getElem?_extract,
    ite_eq_left (by simpa only [Array.size_extract] using lr), Nat.zero_add]

theorem replace_slice_byte (bytes slice : ByteArray) {pos i : Nat} (inside : i < slice.size) :
    (replace bytes pos slice).data[pos + i]? = slice.data[i]? := by
  have h1 : pos + i < (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8) ++
      slice.data).size := by rw [padded_and_slice_size]; omega
  have h2 : (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8)).size ≤
      pos + i := by rw [padded_prefix_size]; omega
  simp only [replace, Array.getElem?_append_left h1, Array.getElem?_append_right h2,
    padded_prefix_size, Nat.add_sub_cancel_left]

theorem replace_gap (bytes slice : ByteArray) {pos i : Nat} (afterObject : bytes.size ≤ i)
    (beforeSlice : i < pos) :
    (replace bytes pos slice).data[i]? = some 0 := by
  have prefixSize : (bytes.data.extract 0 pos).size = bytes.size := by
    simp [Array.size_extract, Nat.min_eq_right (by omega : bytes.size ≤ pos)]
  have h0 : (bytes.data.extract 0 pos).size ≤ i := by simpa [prefixSize] using afterObject
  have h1 : i < (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8)).size := by
    rw [padded_prefix_size]; exact beforeSlice
  have h2 : i < (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8) ++
      slice.data).size := by rw [padded_and_slice_size]; omega
  simp only [replace, Array.getElem?_append_left h2, Array.getElem?_append_left h1,
    Array.getElem?_append_right h0, Array.getElem?_replicate, prefixSize,
    ite_eq_left (show i - bytes.size < pos - bytes.size by omega)]

theorem replace_suffix (bytes slice : ByteArray) {pos i : Nat} (afterSlice : pos + slice.size ≤ i) :
    (replace bytes pos slice).data[i]? = bytes.data[i]? := by
  have h1 : (bytes.data.extract 0 pos ++ Array.replicate (pos - bytes.size) (0 : UInt8) ++
      slice.data).size ≤ i := by simpa only [padded_and_slice_size] using afterSlice
  simp only [replace, Array.getElem?_append_right h1, padded_and_slice_size, Array.getElem?_extract,
    ByteArray.size_data, Nat.min_self, show pos + slice.size + (i - (pos + slice.size)) = i by omega]
  by_cases inside : i < bytes.size
  · rw [ite_eq_left (by omega)]
  · rw [ite_eq_right (by omega)]
    exact (Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt inside)).symm

end SorobanLean.Host.Bytes
