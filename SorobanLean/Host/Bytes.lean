import Std

namespace SorobanLean.Host.Bytes

inductive Error where
  | indexBounds
  | invalidInput
  | arithDomain
  deriving DecidableEq, Repr

def new : ByteArray := ⟨#[]⟩

def get (bytes : ByteArray) (index : Nat) : Except Error Nat :=
  match bytes.data[index]? with
  | some value => .ok value.toNat
  | none => .error .indexBounds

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
  if start ≤ bytes.size ∧ stop ≤ bytes.size then
    if start ≤ stop then .ok ⟨bytes.data.extract start stop⟩
    else .error .invalidInput
  else .error .indexBounds

@[simp]
theorem new_size : Bytes.new.size = 0 := rfl

theorem get_spec (bytes : ByteArray) (index : Nat) :
    get bytes index =
      if h : index < bytes.size then .ok bytes.data[index].toNat else .error .indexBounds := by
  by_cases h : index < bytes.size
  · simp [get, h, getElem?_pos]
  · simp [get, h, getElem?_neg]

theorem len_spec (bytes : ByteArray) (value : Nat) :
    len bytes = .ok value ↔ bytes.size < 2 ^ 32 ∧ value = bytes.size := by
  by_cases h : bytes.size < 2 ^ 32 <;> simp [len, h, eq_comm]

theorem put_spec {bytes result : ByteArray} {index value : Nat}
    (success : put bytes index value = .ok result) :
    value < 256 ∧ index < bytes.size ∧ result.size = bytes.size ∧
      ∀ j : Nat, result.data[j]? =
        if j = index then some (UInt8.ofNat value) else bytes.data[j]? := by
  unfold put at success
  split at success
  · contradiction
  rename_i valueBound
  split at success
  · rename_i indexBound
    cases success
    refine ⟨by omega, indexBound, Array.size_setIfInBounds, fun j => ?_⟩
    by_cases hj : j = index
    · subst j
      simp [Array.getElem?_setIfInBounds_self_of_lt indexBound]
    · simpa only [ite_eq_right hj] using
        (Array.getElem?_setIfInBounds_ne (Ne.symm hj) (a := UInt8.ofNat value))
  · contradiction

theorem del_spec {bytes result : ByteArray} {index : Nat}
    (success : del bytes index = .ok result) :
    index < bytes.size ∧ result.size = bytes.size - 1 ∧
      ∀ j : Nat, result.data[j]? =
        if j < index then bytes.data[j]? else bytes.data[j + 1]? := by
  unfold del at success
  split at success
  · rename_i h
    cases success
    exact ⟨h, Array.size_eraseIdx _ _, fun _ => Array.getElem?_eraseIdx h⟩
  · contradiction

theorem push_spec {bytes result : ByteArray} {value : Nat}
    (success : push bytes value = .ok result) :
    value < 256 ∧ result.size = bytes.size + 1 ∧ result.size < 2 ^ 32 ∧
      ∀ j : Nat, result.data[j]? =
        if j = bytes.size then some (UInt8.ofNat value) else bytes.data[j]? := by
  unfold push at success
  split at success
  · rename_i h
    cases success
    exact ⟨h.1, Array.size_push _, by simpa only [ByteArray.size, Array.size_push] using h.2,
      fun _ => Array.getElem?_push⟩
  · contradiction

theorem pop_spec {bytes result : ByteArray}
    (success : pop bytes = .ok result) :
    0 < bytes.size ∧ result.size = bytes.size - 1 ∧
      ∀ j : Nat, j < result.size → result.data[j]? = bytes.data[j]? := by
  unfold pop at success
  split at success
  · contradiction
  rename_i nonempty
  cases success
  refine ⟨by omega, Array.size_pop, fun j bound => ?_⟩
  have h : j < bytes.data.size - 1 := by
    simpa only [ByteArray.size, Array.size_pop] using bound
  simp only [Array.getElem?_pop, ite_eq_left h]

theorem front_spec (bytes : ByteArray) :
    front bytes = if h : 0 < bytes.size then .ok bytes.data[0].toNat else .error .indexBounds :=
  get_spec bytes 0

theorem back_spec (bytes : ByteArray) :
    back bytes =
      if h : 0 < bytes.size then
        .ok (bytes.data[bytes.size - 1]'(by change bytes.size - 1 < bytes.size; omega)).toNat
      else .error .indexBounds := by
  rw [back, get_spec]
  split
  · rename_i h
    simp [show 0 < bytes.size by omega]
  · rename_i h
    simp [show ¬ 0 < bytes.size by omega]

theorem insert_spec {bytes result : ByteArray} {index value : Nat}
    (success : insert bytes index value = .ok result) :
    value < 256 ∧ index ≤ bytes.size ∧ result.size = bytes.size + 1 ∧ result.size < 2 ^ 32 ∧
      ∀ j : Nat, result.data[j]? =
        if j < index then bytes.data[j]?
        else if j = index then some (UInt8.ofNat value) else bytes.data[j - 1]? := by
  unfold insert at success
  split at success
  · contradiction
  rename_i valueBound
  split at success
  · rename_i indexBound
    split at success
    · rename_i sizeBound
      cases success
      refine ⟨by omega, indexBound, Array.size_insertIdx indexBound,
        by simpa only [ByteArray.size, Array.size_insertIdx indexBound] using sizeBound,
        fun j => ?_⟩
      rw [Array.getElem?_insertIdx indexBound]
      by_cases equal : j = index <;> simp [equal, indexBound]
    · contradiction
  · contradiction

theorem append_spec {left right result : ByteArray} (success : append left right = .ok result) :
    result.size = left.size + right.size ∧ result.size < 2 ^ 32 ∧
      ∀ j : Nat, result.data[j]? =
        if j < left.size then left.data[j]? else right.data[j - left.size]? := by
  unfold append at success
  split at success
  · rename_i h
    cases success
    exact ⟨Array.size_append, by simpa only [ByteArray.size, Array.size_append] using h,
      fun _ => Array.getElem?_append⟩
  · contradiction

theorem slice_spec {bytes result : ByteArray} {start stop : Nat}
    (success : slice bytes start stop = .ok result) :
    start ≤ stop ∧ stop ≤ bytes.size ∧ result.size = stop - start ∧
      ∀ j : Nat, j < result.size → result.data[j]? = bytes.data[start + j]? := by
  unfold slice at success
  split at success
  · rename_i bounds
    split at success
    · rename_i order
      cases success
      refine ⟨order, bounds.2, Array.size_extract_of_le bounds.2, fun j bound => ?_⟩
      have h : j < min stop bytes.data.size - start := by
        simpa only [ByteArray.size, Array.size_extract] using bound
      simp only [Array.getElem?_extract, ite_eq_left h]
    · contradiction
  · contradiction

theorem len_overflow (bytes : ByteArray) (overflow : 2 ^ 32 ≤ bytes.size) :
    len bytes = .error .arithDomain := by
  simp [len, Nat.not_lt.mpr overflow]

theorem put_bad_byte (bytes : ByteArray) (index value : Nat) (badByte : 256 ≤ value) :
    put bytes index value = .error .arithDomain := by
  simp [put, badByte]

theorem put_out_of_bounds (bytes : ByteArray) (index value : Nat)
    (goodByte : value < 256) (outOfBounds : bytes.size ≤ index) :
    put bytes index value = .error .indexBounds := by
  simp [put, Nat.not_le.mpr goodByte, Nat.not_lt.mpr outOfBounds]

theorem del_out_of_bounds (bytes : ByteArray) (index : Nat) (outOfBounds : bytes.size ≤ index) :
    del bytes index = .error .indexBounds := by
  simp [del, Nat.not_lt.mpr outOfBounds]

theorem push_arith_domain (bytes : ByteArray) (value : Nat)
    (invalid : 256 ≤ value ∨ 2 ^ 32 ≤ bytes.size + 1) :
    push bytes value = .error .arithDomain := by
  rcases invalid with badByte | overflow
  · simp [push, Nat.not_lt.mpr badByte]
  · simp [push, Nat.not_lt.mpr overflow]

theorem pop_empty (bytes : ByteArray) (empty : bytes.size = 0) :
    pop bytes = .error .indexBounds := by
  simp [pop, empty]

theorem insert_bad_byte (bytes : ByteArray) (index value : Nat) (badByte : 256 ≤ value) :
    insert bytes index value = .error .arithDomain := by
  simp [insert, badByte]

theorem insert_out_of_bounds (bytes : ByteArray) (index value : Nat)
    (goodByte : value < 256) (outOfBounds : bytes.size < index) :
    insert bytes index value = .error .indexBounds := by
  simp [insert, Nat.not_le.mpr goodByte, Nat.not_le.mpr outOfBounds]

theorem insert_overflow (bytes : ByteArray) (index value : Nat) (goodByte : value < 256)
    (inBounds : index ≤ bytes.size) (overflow : 2 ^ 32 ≤ bytes.size + 1) :
    insert bytes index value = .error .arithDomain := by
  simp [insert, Nat.not_le.mpr goodByte, inBounds, Nat.not_lt.mpr overflow]

theorem append_overflow (left right : ByteArray) (overflow : 2 ^ 32 ≤ left.size + right.size) :
    append left right = .error .arithDomain := by
  simp [append, Nat.not_lt.mpr overflow]

theorem slice_out_of_bounds (bytes : ByteArray) (start stop : Nat)
    (outOfBounds : bytes.size < start ∨ bytes.size < stop) :
    slice bytes start stop = .error .indexBounds := by
  rcases outOfBounds with badStart | badStop
  · simp [slice, Nat.not_le.mpr badStart]
  · simp [slice, Nat.not_le.mpr badStop]

theorem slice_reversed (bytes : ByteArray) (start stop : Nat)
    (bounds : start ≤ bytes.size ∧ stop ≤ bytes.size) (reversed : stop < start) :
    slice bytes start stop = .error .invalidInput := by
  simp [slice, bounds, Nat.not_le.mpr reversed]

end SorobanLean.Host.Bytes
