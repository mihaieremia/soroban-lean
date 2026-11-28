import SorobanLean.Host.VectorModel
import SorobanLean.Host.RuntimeVal

namespace SorobanLean.SDK.Vector

/-!
Decoded semantics of Soroban SDK 29.0.1 `Vec<T>`. The list contains host
values, and the supplied decoder models `T::try_from_val`. The outer result
models execution failure. The inner result of a `try_*` method is the ordinary
Rust return value. Metering, object handles and allocation are host concerns.
-/

open SorobanLean.Host

inductive Error where
  | host (error : VectorModel.Error)
  | conversionPanic
  | rangeBoundOverflow
  deriving DecidableEq, Repr

abbrev Result := Except Error

private def liftHost (result : Except VectorModel.Error α) : Result α :=
  result.mapError Error.host

private def unwrapConversion : Except ε α → Result α
  | .ok value => .ok value
  | .error _ => .error .conversionPanic

abbrev new : List α := VectorModel.new

/-- `Vec<T>::try_from_val` checks the outer vector before any element is read. -/
def try_from_val : RuntimeVal → Except Unit (List RuntimeVal)
  | .vector values => .ok values
  | _ => .error ()

theorem try_from_val_spec (value : RuntimeVal) (values : List RuntimeVal) :
    try_from_val value = .ok values ↔ value = .vector values := by
  cases value <;> simp [try_from_val]

def len (values : List α) : Result UInt32 :=
  (liftHost (VectorModel.len values)).map UInt32.ofNat

def is_empty (values : List α) : Result Bool :=
  (len values).map (· == 0)

def try_get_unchecked (decode : α → Except ε β) (values : List α) (index : UInt32) :
    Result (Except ε β) :=
  (liftHost (VectorModel.get values index.toNat)).map decode

def try_get (decode : α → Except ε β) (values : List α) (index : UInt32) :
    Result (Except ε (Option β)) := do
  if index.toNat < (← len values).toNat then
    (try_get_unchecked decode values index).map (·.map some)
  else return .ok none

def get_unchecked (decode : α → Except ε β) (values : List α) (index : UInt32) : Result β := do
  unwrapConversion (← try_get_unchecked decode values index)

def get (decode : α → Except ε β) (values : List α) (index : UInt32) : Result (Option β) := do
  unwrapConversion (← try_get decode values index)

def try_first_unchecked (decode : α → Except ε β) (values : List α) : Result (Except ε β) :=
  (liftHost (VectorModel.front values)).map decode

def try_last_unchecked (decode : α → Except ε β) (values : List α) : Result (Except ε β) :=
  (liftHost (VectorModel.back values)).map decode

def try_first (decode : α → Except ε β) (values : List α) : Result (Except ε (Option β)) := do
  if ← is_empty values then return .ok none
  (try_first_unchecked decode values).map (·.map some)

def try_last (decode : α → Except ε β) (values : List α) : Result (Except ε (Option β)) := do
  if ← is_empty values then return .ok none
  (try_last_unchecked decode values).map (·.map some)

def first_unchecked (decode : α → Except ε β) (values : List α) : Result β := do
  unwrapConversion (← try_first_unchecked decode values)

def last_unchecked (decode : α → Except ε β) (values : List α) : Result β := do
  unwrapConversion (← try_last_unchecked decode values)

def first (decode : α → Except ε β) (values : List α) : Result (Option β) := do
  unwrapConversion (← try_first decode values)

def last (decode : α → Except ε β) (values : List α) : Result (Option β) := do
  unwrapConversion (← try_last decode values)

def set (values : List α) (index : UInt32) (encoded : α) : Result (List α) :=
  liftHost (VectorModel.put values index.toNat encoded)

def push_front (values : List α) (encoded : α) : Result (List α) :=
  liftHost (VectorModel.pushFront values encoded)

def push_back (values : List α) (encoded : α) : Result (List α) :=
  liftHost (VectorModel.pushBack values encoded)

def insert (values : List α) (index : UInt32) (encoded : α) : Result (List α) :=
  liftHost (VectorModel.insert values index.toNat encoded)

def append (values suffix : List α) : Result (List α) :=
  liftHost (VectorModel.append values suffix)

def remove_unchecked (values : List α) (index : UInt32) : Result (List α) :=
  liftHost (VectorModel.del values index.toNat)

def remove (values : List α) (index : UInt32) : Result (Option Unit × List α) := do
  if index.toNat < (← len values).toNat then
    return (some (), ← remove_unchecked values index)
  else return (none, values)

private def pop (values : List α) (read : Result (Except ε β))
    (update : List α → Except VectorModel.Error (List α)) : Result (Except ε β × List α) :=
  read.bind fun
    | .error error => .ok (.error error, values)
    | .ok value => (liftHost (update values)).map fun after => (.ok value, after)

def try_pop_front_unchecked (decode : α → Except ε β) (values : List α) :
    Result (Except ε β × List α) :=
  pop values (try_first_unchecked decode values) VectorModel.popFront

def try_pop_back_unchecked (decode : α → Except ε β) (values : List α) :
    Result (Except ε β × List α) :=
  pop values (try_last_unchecked decode values) VectorModel.popBack

def try_pop_front (decode : α → Except ε β) (values : List α) :
    Result (Except ε (Option β) × List α) := do
  if ← is_empty values then return (.ok none, values)
  let (value, after) ← try_pop_front_unchecked decode values
  return (value.map some, after)

def try_pop_back (decode : α → Except ε β) (values : List α) :
    Result (Except ε (Option β) × List α) := do
  if ← is_empty values then return (.ok none, values)
  let (value, after) ← try_pop_back_unchecked decode values
  return (value.map some, after)

private def unwrapPop (result : Result (Except ε β × List α)) : Result (β × List α) :=
  result.bind fun (value, after) => (unwrapConversion value).map (·, after)

def pop_front (decode : α → Except ε β) (values : List α) : Result (Option β × List α) :=
  unwrapPop (try_pop_front decode values)

def pop_back (decode : α → Except ε β) (values : List α) : Result (Option β × List α) :=
  unwrapPop (try_pop_back decode values)

def pop_front_unchecked (decode : α → Except ε β) (values : List α) : Result (β × List α) :=
  unwrapPop (try_pop_front_unchecked decode values)

def pop_back_unchecked (decode : α → Except ε β) (values : List α) : Result (β × List α) :=
  unwrapPop (try_pop_back_unchecked decode values)

inductive Bound where
  | included (index : UInt32)
  | excluded (index : UInt32)
  | unbounded
  deriving DecidableEq, Repr

private def checkedIncrement (index : UInt32) : Result Nat :=
  if index.toNat + 1 < 2^32 then .ok (index.toNat + 1) else .error .rangeBoundOverflow

def slice (values : List α) (start stop : Bound) : Result (List α) := do
  let first ← match start with
    | .included index => pure index.toNat
    | .excluded index => checkedIncrement index
    | .unbounded => pure 0
  let last ← match stop with
    | .included index => checkedIncrement index
    | .excluded index => pure index.toNat
    | .unbounded => (len values).map UInt32.toNat
  liftHost (VectorModel.slice values first last)

inductive SearchError (ε : Type u) where
  | compare (error : ε)
  | host (error : VectorModel.Error)
  deriving DecidableEq, Repr

private def checkedIndex (index : Option Nat) : Except VectorModel.Error (Option UInt32) :=
  match index with
  | none => .ok none
  | some value =>
    if value < 2^32 then .ok (some (UInt32.ofNat value)) else .error .arithDomain

def first_index_of (compare : α → α → Except ε Ordering) (values : List α) (encoded : α) :
    Except (SearchError ε) (Option UInt32) := do
  let index ← (VectorModel.firstIndexOf compare values encoded).mapError SearchError.compare
  (checkedIndex index).mapError SearchError.host

def last_index_of (compare : α → α → Except ε Ordering) (values : List α) (encoded : α) :
    Except (SearchError ε) (Option UInt32) := do
  let index ← (VectorModel.lastIndexOf compare values encoded).mapError SearchError.compare
  (checkedIndex index).mapError SearchError.host

def contains (compare : α → α → Except ε Ordering) (values : List α) (encoded : α) :
    Except (SearchError ε) Bool :=
  (first_index_of compare values encoded).map Option.isSome

/-- The SDK returns the low word as an index and uses the high word as a flag. -/
def decodeBinarySearch (word : BitVec 64) : Except UInt32 UInt32 :=
  let high := UInt32.ofNat (word.toNat / 2^32)
  let low := UInt32.ofNat word.toNat
  if high = 1 then .ok low else .error low

def binary_search (compare : α → α → Except ε Ordering) (values : List α) (encoded : α) :
    Except (SearchError ε) (Except UInt32 UInt32) := do
  let result ← (VectorModel.binarySearch compare values encoded).mapError SearchError.compare
  let word ← (VectorModel.packBinarySearch result).mapError SearchError.host
  return decodeBinarySearch word

@[simp] theorem len_of_valid (values : List α) (fits : values.length < 2^32) :
    len values = .ok (UInt32.ofNat values.length) := by
  simp [len, liftHost, VectorModel.len, fits, Except.map, Except.mapError]

theorem is_empty_spec (values : List α) (fits : values.length < 2^32) :
    is_empty values = .ok values.isEmpty := by
  have length : (UInt32.ofNat values.length).toNat = values.length := UInt32.toNat_ofNat_of_lt' fits
  by_cases empty : values.length = 0
  · have nil := List.length_eq_zero_iff.mp empty
    subst values
    rfl
  · have nonzero : UInt32.ofNat values.length ≠ 0 := by
      intro equal
      apply empty
      simpa [equal] using length.symm
    have present : values ≠ [] := by
      intro equal
      simp [equal] at empty
    simp only [is_empty, len_of_valid _ fits, Except.map, Except.ok.injEq]
    rw [beq_eq_false_iff_ne.mpr nonzero, List.isEmpty_eq_false_iff.mpr present]

theorem try_get_spec (decode : α → Except ε β) (values : List α) (index : UInt32)
    (fits : values.length < 2^32) :
    try_get decode values index = .ok
      (match values[index.toNat]? with
       | none => .ok none
       | some value => (decode value).map some) := by
  rw [try_get, len_of_valid _ fits]
  have length := UInt32.toNat_ofNat_of_lt' fits
  by_cases bound : index.toNat < values.length
  · simp [try_get_unchecked, VectorModel.get_spec, liftHost, Except.mapError, Except.map,
      getElem?_pos, bound, length, Bind.bind, Except.bind]
  · simp [getElem?_neg, bound, length, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem try_get_unchecked_outside (decode : α → Except ε β) (values : List α) (index : UInt32)
    (outside : values.length ≤ index.toNat) :
    try_get_unchecked decode values index = .error (.host .indexBounds) := by
  simp [try_get_unchecked, VectorModel.get_spec, Nat.not_lt.mpr outside, liftHost,
    Except.mapError, Except.map]

theorem get_none_outside (decode : α → Except ε β) (values : List α) (index : UInt32)
    (fits : values.length < 2^32) (outside : values.length ≤ index.toNat) :
    get decode values index = .ok none := by
  simp [get, try_get_spec _ _ _ fits, getElem?_neg, Nat.not_lt.mpr outside,
    unwrapConversion, Bind.bind, Except.bind]

theorem get_conversion_panics (decode : α → Except ε β) (values : List α) (index : UInt32)
    (fits : values.length < 2^32) (value : α) (found : values[index.toNat]? = some value)
    (error : ε) (failed : decode value = .error error) :
    get decode values index = .error .conversionPanic := by
  simp [get, try_get_spec _ _ _ fits, found, failed, Except.map, unwrapConversion, Bind.bind, Except.bind]

/-- `VecTryIter<T>` traverses a snapshot of the underlying vector object. -/
structure TryIter (α : Type u) where
  values : List α
  start : Nat
  stop : Nat
  deriving DecidableEq, Repr

def try_iter (values : List α) : Result (TryIter α) :=
  (len values).map fun length => ⟨values, 0, length.toNat⟩

def TryIter.len (iter : TryIter α) : Nat := iter.stop - iter.start

def TryIter.next (decode : α → Except ε β) (iter : TryIter α) :
    Result (Option (Except ε β) × TryIter α) := do
  if iter.start < iter.stop then
    let item ← try_get_unchecked decode iter.values (UInt32.ofNat iter.start)
    return (some item, {iter with start := iter.start + 1})
  else return (none, iter)

def TryIter.next_back (decode : α → Except ε β) (iter : TryIter α) :
    Result (Option (Except ε β) × TryIter α) := do
  if iter.start < iter.stop then
    let stop := iter.stop - 1
    let item ← try_get_unchecked decode iter.values (UInt32.ofNat stop)
    return (some item, {iter with stop})
  else return (none, iter)

theorem try_iter_spec (values : List α) (fits : values.length < 2^32) :
    try_iter values = .ok ⟨values, 0, values.length⟩ := by
  simp [try_iter, len_of_valid _ fits, UInt32.toNat_ofNat_of_lt' fits, Except.map]

theorem next_exhausted (decode : α → Except ε β) (iter : TryIter α)
    (exhausted : iter.stop ≤ iter.start) : iter.next decode = .ok (none, iter) := by
  simp [TryIter.next, Nat.not_lt.mpr exhausted, Pure.pure, Except.pure]

theorem next_back_exhausted (decode : α → Except ε β) (iter : TryIter α)
    (exhausted : iter.stop ≤ iter.start) : iter.next_back decode = .ok (none, iter) := by
  simp [TryIter.next_back, Nat.not_lt.mpr exhausted, Pure.pure, Except.pure]

private theorem try_get_unchecked_at (decode : α → Except ε β) (values : List α) (index : Nat)
    (available : index < values.length) (fits : index < 2^32) :
    try_get_unchecked decode values (UInt32.ofNat index) = .ok (decode values[index]) := by
  simp [try_get_unchecked, VectorModel.get_spec, UInt32.toNat_ofNat_of_lt' fits, available,
    liftHost, Except.mapError, Except.map]

/-- Every yielded item consumes one position, including a conversion error. -/
theorem next_ordered (decode : α → Except ε β) (iter : TryIter α)
    (beforeEnd : iter.start < iter.stop) (bounded : iter.stop ≤ iter.values.length)
    (fits : iter.values.length < 2^32) :
    iter.next decode = .ok
      (some (decode (iter.values[iter.start]'(by omega))), {iter with start := iter.start + 1}) := by
  simp [TryIter.next, beforeEnd,
    try_get_unchecked_at decode iter.values iter.start (by omega) (by omega),
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem next_back_ordered (decode : α → Except ε β) (iter : TryIter α)
    (beforeEnd : iter.start < iter.stop) (bounded : iter.stop ≤ iter.values.length)
    (fits : iter.values.length < 2^32) :
    let stop := iter.stop - 1
    iter.next_back decode = .ok
      (some (decode (iter.values[stop]'(by omega))), {iter with stop}) := by
  simp [TryIter.next_back, beforeEnd,
    try_get_unchecked_at decode iter.values (iter.stop - 1) (by omega) (by omega),
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem remove_outside (values : List α) (index : UInt32) (fits : values.length < 2^32)
    (outside : values.length ≤ index.toNat) : remove values index = .ok (none, values) := by
  simp [remove, len_of_valid _ fits, UInt32.toNat_ofNat_of_lt' fits, Nat.not_lt.mpr outside,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem remove_inside (values : List α) (index : UInt32) (fits : values.length < 2^32)
    (inside : index.toNat < values.length) :
    remove values index = .ok (some (), values.eraseIdx index.toNat) := by
  simp [remove, len_of_valid _ fits, UInt32.toNat_ofNat_of_lt' fits, remove_unchecked, VectorModel.del,
    liftHost, Except.mapError, inside, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem slice_exclusive (values : List α) (start stop : UInt32) :
    slice values (.included start) (.excluded stop) =
      liftHost (VectorModel.slice values start.toNat stop.toNat) := rfl

theorem slice_excluded_start_overflow (values : List α) (index : UInt32) (stop : Bound)
    (overflow : 2^32 ≤ index.toNat + 1) :
    slice values (.excluded index) stop = .error .rangeBoundOverflow := by
  simp [slice, checkedIncrement, Nat.not_lt.mpr overflow, Bind.bind, Except.bind]

theorem slice_included_stop_overflow (values : List α) (index : UInt32) (start : UInt32)
    (overflow : 2^32 ≤ index.toNat + 1) :
    slice values (.included start) (.included index) = .error .rangeBoundOverflow := by
  simp [slice, checkedIncrement, Nat.not_lt.mpr overflow, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem try_first_spec (decode : α → Except ε β) (values : List α)
    (fits : values.length < 2^32) :
    try_first decode values = .ok
      (match values.head? with
       | none => .ok none
       | some value => (decode value).map some) := by
  rw [try_first, is_empty_spec _ fits]
  cases values <;> rfl

theorem try_last_spec (decode : α → Except ε β) (values : List α)
    (fits : values.length < 2^32) :
    try_last decode values = .ok
      (match values.getLast? with
       | none => .ok none
       | some value => (decode value).map some) := by
  rw [try_last, is_empty_spec _ fits]
  cases values with
  | nil => rfl
  | cons head tail =>
    have existsLast : (head :: tail).getLast? ≠ none := by simp
    cases last : (head :: tail).getLast? with
    | none => exact False.elim (existsLast last)
    | some value =>
      simp [try_last_unchecked, VectorModel.back, last, liftHost, Except.mapError, Except.map,
        Bind.bind, Except.bind]
      rfl

theorem try_pop_front_conversion_error (decode : α → Except ε β) (head : α) (tail : List α)
    (error : ε) (fits : (head :: tail).length < 2^32) (failed : decode head = .error error) :
    try_pop_front decode (head :: tail) = .ok (.error error, head :: tail) := by
  rw [try_pop_front, is_empty_spec _ fits]
  have read : try_first_unchecked decode (head :: tail) = .ok (.error error) := by
    change (Except.ok (decode head) : Result (Except ε β)) = Except.ok (.error error)
    rw [failed]
  simp [try_pop_front_unchecked, pop, read, Bind.bind, Except.bind, Except.map, Pure.pure, Except.pure]

theorem try_pop_front_success (decode : α → Except ε β) (head : α) (tail : List α)
    (value : β) (fits : (head :: tail).length < 2^32) (decoded : decode head = .ok value) :
    try_pop_front decode (head :: tail) = .ok (.ok (some value), tail) := by
  rw [try_pop_front, is_empty_spec _ fits]
  have read : try_first_unchecked decode (head :: tail) = .ok (.ok value) := by
    change (Except.ok (decode head) : Result (Except ε β)) = Except.ok (.ok value)
    rw [decoded]
  simp [try_pop_front_unchecked, pop, read, VectorModel.popFront, liftHost, Except.mapError,
    Bind.bind, Except.bind, Except.map, Pure.pure, Except.pure]

theorem try_pop_back_conversion_error (decode : α → Except ε β) (before : List α) (last : α)
    (error : ε) (fits : (before ++ [last]).length < 2^32) (failed : decode last = .error error) :
    try_pop_back decode (before ++ [last]) = .ok (.error error, before ++ [last]) := by
  rw [try_pop_back, is_empty_spec _ fits]
  have read : try_last_unchecked decode (before ++ [last]) = .ok (.error error) := by
    have final : (before ++ [last]).getLast? = some last := by simp
    simp [try_last_unchecked, VectorModel.back, final, liftHost, Except.mapError, Except.map]
    change (Except.ok (decode last) : Result (Except ε β)) = _
    rw [failed]
  have present : (before ++ [last]).isEmpty = false := by simp
  simp [present, try_pop_back_unchecked, pop, read, Bind.bind, Except.bind, Except.map,
    Pure.pure, Except.pure]

theorem try_pop_back_success (decode : α → Except ε β) (before : List α) (last : α)
    (value : β) (fits : (before ++ [last]).length < 2^32) (decoded : decode last = .ok value) :
    try_pop_back decode (before ++ [last]) = .ok (.ok (some value), before) := by
  rw [try_pop_back, is_empty_spec _ fits]
  have read : try_last_unchecked decode (before ++ [last]) = .ok (.ok value) := by
    have final : (before ++ [last]).getLast? = some last := by simp
    simp [try_last_unchecked, VectorModel.back, final, liftHost, Except.mapError, Except.map]
    change (Except.ok (decode last) : Result (Except ε β)) = _
    rw [decoded]
  have present : (before ++ [last]).isEmpty = false := by simp
  simp [present, try_pop_back_unchecked, pop, read, VectorModel.popBack, liftHost, Except.mapError,
    Bind.bind, Except.bind, Except.map, Pure.pure, Except.pure]

theorem try_pop_empty (decode : α → Except ε β) :
    try_pop_front decode [] = .ok (.ok none, []) ∧
    try_pop_back decode [] = .ok (.ok none, []) := ⟨rfl, rfl⟩

theorem first_index_of_some {compare : α → α → Except ε Ordering} {values : List α}
    {encoded : α} {index : Nat} (fits : values.length < 2^32)
    (raw : VectorModel.firstIndexOf compare values encoded = .ok (some index)) :
    first_index_of compare values encoded = .ok (some (UInt32.ofNat index)) := by
  obtain ⟨before, value, after, shape, offset, _⟩ := VectorModel.first_index_of_found raw
  have inside : index < 2^32 := by
    rw [shape] at fits
    simp [offset] at fits ⊢
    omega
  simp [first_index_of, raw, checkedIndex, inside, Except.mapError, Bind.bind, Except.bind]

theorem last_index_of_some {compare : α → α → Except ε Ordering} {values : List α}
    {encoded : α} {index : Nat} (fits : values.length < 2^32)
    (raw : VectorModel.lastIndexOf compare values encoded = .ok (some index)) :
    last_index_of compare values encoded = .ok (some (UInt32.ofNat index)) := by
  obtain ⟨before, value, after, shape, offset, _⟩ := VectorModel.last_index_of_found raw
  have inside : index < 2^32 := by
    rw [shape] at fits
    simp [offset] at fits ⊢
    omega
  simp [last_index_of, raw, checkedIndex, inside, Except.mapError, Bind.bind, Except.bind]

theorem first_index_of_none {compare : α → α → Except ε Ordering} {values : List α}
    {encoded : α} (raw : VectorModel.firstIndexOf compare values encoded = .ok none) :
    first_index_of compare values encoded = .ok none := by
  simp [first_index_of, raw, checkedIndex, Except.mapError, Bind.bind, Except.bind]

theorem last_index_of_none {compare : α → α → Except ε Ordering} {values : List α}
    {encoded : α} (raw : VectorModel.lastIndexOf compare values encoded = .ok none) :
    last_index_of compare values encoded = .ok none := by
  simp [last_index_of, raw, checkedIndex, Except.mapError, Bind.bind, Except.bind]

theorem decode_binary_search_found (index : Nat) (fits : index < 2^32) :
    decodeBinarySearch (BitVec.ofNat 64 (index + 2^32)) = .ok (UInt32.ofNat index) := by
  have wordFits : index + 2^32 < 2^64 := by omega
  have flag : (index + 2^32) / 2^32 = 1 := by omega
  have low : UInt32.ofNat (index + 2^32) = UInt32.ofNat index := by
    apply UInt32.toNat_inj.mp
    simp
  simp [decodeBinarySearch, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wordFits, flag, low]

theorem decode_binary_search_missing (index : Nat) (fits : index < 2^32) :
    decodeBinarySearch (BitVec.ofNat 64 index) = .error (UInt32.ofNat index) := by
  have wordFits : index < 2^64 := by omega
  simp [decodeBinarySearch, BitVec.toNat_ofNat, Nat.mod_eq_of_lt wordFits, Nat.div_eq_of_lt fits]

theorem binary_search_found {compare : α → α → Except ε Ordering} {values : List α}
    {encoded : α} {index : Nat} (fits : values.length < 2^32)
    (raw : VectorModel.binarySearch compare values encoded = .ok (.found index)) :
    binary_search compare values encoded = .ok (.ok (UInt32.ofNat index)) := by
  have bound := VectorModel.binary_search_index_bound raw
  change index ≤ values.length at bound
  have inside := Nat.lt_of_le_of_lt bound fits
  simp [binary_search, raw, VectorModel.pack_binary_search_found index inside,
    decode_binary_search_found index inside, Except.mapError, Bind.bind, Except.bind, Pure.pure,
    Except.pure]

theorem binary_search_missing {compare : α → α → Except ε Ordering} {values : List α}
    {encoded : α} {index : Nat} (fits : values.length < 2^32)
    (raw : VectorModel.binarySearch compare values encoded = .ok (.missing index)) :
    binary_search compare values encoded = .ok (.error (UInt32.ofNat index)) := by
  have bound := VectorModel.binary_search_index_bound raw
  change index ≤ values.length at bound
  have inside := Nat.lt_of_le_of_lt bound fits
  simp [binary_search, raw, VectorModel.pack_binary_search_missing index inside,
    decode_binary_search_missing index inside, Except.mapError, Bind.bind, Except.bind, Pure.pure,
    Except.pure]

end SorobanLean.SDK.Vector
