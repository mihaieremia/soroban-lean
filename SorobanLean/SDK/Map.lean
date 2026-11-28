import SorobanLean.Host.MapModel
import SorobanLean.SDK.Vector

namespace SorobanLean.SDK.Map

open SorobanLean.Host.MapModel (Entries KeyCompare)
open SorobanLean.Host (RuntimeVal)

/-!
Decoded semantics for the Soroban SDK 29.0.1 ordered map. Keys passed into
these operations have already been converted with `IntoVal`. Typed values
returned by the host are converted with the supplied `TryFromVal` model.
The outer result models execution failure. An inner result in a `try_*`
operation models a Rust return value.
-/

inductive Error (ε : Type u) where
  | host (error : Host.MapModel.Error ε)
  | conversionPanic
  deriving DecidableEq, Repr

abbrev Result (ε : Type u) := Except (Error ε)

private def liftHost (result : Except (Host.MapModel.Error ε) α) : Result ε α :=
  result.mapError Error.host

private def unwrapConversion : Except δ α → Result ε α
  | .ok value => .ok value
  | .error _ => .error .conversionPanic

abbrev new : Entries κ ν := Host.MapModel.new

/-- `Map<K, V>::try_from_val` checks the outer map before reading any entry. -/
def try_from_val : RuntimeVal → Except Unit (Entries RuntimeVal RuntimeVal)
  | .map entries => .ok entries
  | _ => .error ()

theorem try_from_val_spec (value : RuntimeVal) (entries : Entries RuntimeVal RuntimeVal) :
    try_from_val value = .ok entries ↔ value = .map entries := by
  cases value <;> simp [try_from_val]

def contains_key (cmp : KeyCompare κ ε) (entries : Entries κ ν) (key : κ) : Result ε Bool :=
  liftHost (Host.MapModel.has cmp entries key)

def try_get_unchecked (cmp : KeyCompare κ ε) (decode : ν → Except δ α)
    (entries : Entries κ ν) (key : κ) : Result ε (Except δ α) :=
  (liftHost (Host.MapModel.get cmp entries key)).map decode

def try_get (cmp : KeyCompare κ ε) (decode : ν → Except δ α)
    (entries : Entries κ ν) (key : κ) : Result ε (Except δ (Option α)) := do
  if ← contains_key cmp entries key then
    (try_get_unchecked cmp decode entries key).map (·.map some)
  else return .ok none

def get_unchecked (cmp : KeyCompare κ ε) (decode : ν → Except δ α)
    (entries : Entries κ ν) (key : κ) : Result ε α := do
  unwrapConversion (← try_get_unchecked cmp decode entries key)

def get (cmp : KeyCompare κ ε) (decode : ν → Except δ α)
    (entries : Entries κ ν) (key : κ) : Result ε (Option α) := do
  unwrapConversion (← try_get cmp decode entries key)

def set (cmp : KeyCompare κ ε) (entries : Entries κ ν) (key : κ) (value : ν) :
    Result ε (Entries κ ν) :=
  liftHost (Host.MapModel.put cmp entries key value)

def from_array (cmp : KeyCompare κ ε) (pairs : Entries κ ν) :
    Result ε (Entries κ ν) :=
  pairs.foldlM (fun map (key, value) => set cmp map key value) new

def remove_unchecked (cmp : KeyCompare κ ε) (entries : Entries κ ν) (key : κ) :
    Result ε (Entries κ ν) :=
  liftHost (Host.MapModel.del cmp entries key)

def remove (cmp : KeyCompare κ ε) (entries : Entries κ ν) (key : κ) :
    Result ε (Option Unit × Entries κ ν) := do
  if ← contains_key cmp entries key then
    return (some (), ← remove_unchecked cmp entries key)
  else return (none, entries)

/-- The SDK converts only the vector object, deferring element conversions to its users. -/
abbrev keys := @Host.MapModel.keys

abbrev values := @Host.MapModel.values

def len {ε : Type u} (entries : Entries κ ν) : Result ε UInt32 :=
  (liftHost (Host.MapModel.len entries)).map UInt32.ofNat

def is_empty {ε : Type u} (entries : Entries κ ν) : Result ε Bool :=
  (len entries).map (· == 0)

theorem try_get_missing (cmp : KeyCompare κ ε) (decode : ν → Except δ α)
    (entries : Entries κ ν) (key : κ) (absent : Host.MapModel.has cmp entries key = .ok false) :
    try_get cmp decode entries key = .ok (.ok none) := by
  simp [try_get, contains_key, liftHost, absent, Except.mapError, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem try_get_present (cmp : KeyCompare κ ε) (decode : ν → Except δ α)
    (entries : Entries κ ν) (key : κ) (value : ν)
    (found : Host.MapModel.get cmp entries key = .ok value) :
    try_get cmp decode entries key = .ok ((decode value).map some) := by
  have contains := Host.MapModel.has_iff_lookup.mpr ⟨value, found⟩
  simp [try_get, contains_key, try_get_unchecked, liftHost, contains, found, Except.mapError,
    Bind.bind, Except.bind, Except.map]

theorem try_get_after_set {cmp : KeyCompare κ ε} {entries next : Entries κ ν} {key : κ}
    {value : ν} (decode : ν → Except δ α)
    (transitive : ∀ a b c, cmp a b = .ok .lt → cmp b c = .ok .lt → cmp a c = .ok .lt)
    (reflexive : ∀ k, cmp k k = .ok .eq)
    (reverse : ∀ a b, cmp a b = .ok .lt → cmp b a = .ok .gt)
    (updated : set cmp entries key value = .ok next) :
    try_get cmp decode next key = .ok ((decode value).map some) := by
  have put : Host.MapModel.put cmp entries key value = .ok next := by
    cases result : Host.MapModel.put cmp entries key value <;>
      simp_all [set, liftHost, Except.mapError]
  exact try_get_present cmp decode next key value
    (Host.MapModel.get_put_same transitive reflexive reverse put)

theorem get_conversion_panics (cmp : KeyCompare κ ε) (decode : ν → Except δ α)
    (entries : Entries κ ν) (key : κ) (value : ν) (error : δ)
    (found : Host.MapModel.get cmp entries key = .ok value) (invalid : decode value = .error error) :
    get cmp decode entries key = .error .conversionPanic := by
  simp [get, try_get_present _ _ _ _ _ found, invalid, Except.map, unwrapConversion, Bind.bind,
    Except.bind]

theorem get_missing (cmp : KeyCompare κ ε) (decode : ν → Except δ α)
    (entries : Entries κ ν) (key : κ) (absent : Host.MapModel.has cmp entries key = .ok false) :
    get cmp decode entries key = .ok none := by
  simp [get, try_get_missing _ _ _ _ absent, unwrapConversion, Bind.bind, Except.bind]

theorem try_get_unchecked_host_error (cmp : KeyCompare κ ε) (decode : ν → Except δ α)
    (entries : Entries κ ν) (key : κ) (error : Host.MapModel.Error ε)
    (failure : Host.MapModel.get cmp entries key = .error error) :
    try_get_unchecked cmp decode entries key = .error (.host error) := by
  simp [try_get_unchecked, liftHost, failure, Except.mapError, Except.map]

theorem remove_missing (cmp : KeyCompare κ ε) (entries : Entries κ ν) (key : κ)
    (absent : Host.MapModel.has cmp entries key = .ok false) :
    remove cmp entries key = .ok (none, entries) := by
  simp [remove, contains_key, liftHost, absent, Except.mapError, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem remove_present (cmp : KeyCompare κ ε) (entries next : Entries κ ν) (key : κ)
    (value : ν) (found : Host.MapModel.get cmp entries key = .ok value)
    (removed : Host.MapModel.del cmp entries key = .ok next) :
    remove cmp entries key = .ok (some (), next) := by
  have contains := Host.MapModel.has_iff_lookup.mpr ⟨value, found⟩
  simp [remove, contains_key, remove_unchecked, contains, removed, liftHost, Except.mapError,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem from_array_snoc (cmp : KeyCompare κ ε) (pairs : Entries κ ν) (key : κ) (value : ν) :
    from_array cmp (pairs ++ [(key, value)]) =
      (from_array cmp pairs).bind (fun map => set cmp map key value) := by
  simp [from_array, List.foldlM_append]
  rfl

theorem len_spec (entries : Entries κ ν) (fits : entries.length < 2^32) :
    (len entries : Result ε UInt32) = .ok (.ofNat entries.length) := by
  simp [len, Host.MapModel.len, fits, liftHost, Except.mapError, Except.map]

theorem is_empty_spec (entries : Entries κ ν) (fits : entries.length < 2^32) :
    (is_empty entries : Result ε Bool) = .ok entries.isEmpty := by
  simp only [is_empty, len_spec _ fits, Except.map, Except.ok.injEq]
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, List.isEmpty_iff_length_eq_zero, ← UInt32.toNat_inj,
    UInt32.toNat_ofNat_of_lt' fits]
  rfl

theorem try_get_key_at (decode : κ → Except δ α) (entries : Entries κ ν) (index : UInt32)
    (fits : entries.length < 2^32) :
    Vector.try_get decode (keys entries) index = .ok
      (match entries[index.toNat]? with
       | none => .ok none
       | some (key, _) => (decode key).map some) := by
  rw [Vector.try_get_spec _ _ _ (by simpa [Host.MapModel.keys] using fits)]
  simp only [Host.MapModel.keys, List.getElem?_map]
  cases entries[index.toNat]? <;> rfl

theorem try_get_value_at (decode : ν → Except δ α) (entries : Entries κ ν) (index : UInt32)
    (fits : entries.length < 2^32) :
    Vector.try_get decode (values entries) index = .ok
      (match entries[index.toNat]? with
       | none => .ok none
       | some (_, value) => (decode value).map some) := by
  rw [Vector.try_get_spec _ _ _ (by simpa [Host.MapModel.values] using fits)]
  simp only [Host.MapModel.values, List.getElem?_map]
  cases entries[index.toNat]? <;> rfl

/-- The snapshot holds the ordered entries traversed from either end. -/
structure TryIter (κ : Type u) (ν : Type v) where
  entries : Entries κ ν
  begin : Nat
  endExclusive : Nat

def try_iter (entries : Entries κ ν) : Result ε (TryIter κ ν) :=
  (len entries).map fun length => ⟨entries, 0, length.toNat⟩

private def readPair (decodeKey : κ → Except δ α) (decodeValue : ν → Except τ β)
    (entries : Entries κ ν) (index : Nat) : Result ε (Except Unit (α × β)) := do
  let key ← liftHost (Host.MapModel.keyByPos entries index)
  let value ← liftHost (Host.MapModel.valByPos entries index)
  return ((decodeKey key).mapError (fun _ => ())).bind fun k =>
    ((decodeValue value).mapError (fun _ => ())).map (k, ·)

def TryIter.next (decodeKey : κ → Except δ α) (decodeValue : ν → Except τ β)
    (iter : TryIter κ ν) : Result ε (Option (Except Unit (α × β)) × TryIter κ ν) := do
  if iter.begin < iter.endExclusive then
    let item ← readPair decodeKey decodeValue iter.entries iter.begin
    return (some item, {iter with begin := iter.begin + 1})
  else return (none, iter)

def TryIter.next_back (decodeKey : κ → Except δ α) (decodeValue : ν → Except τ β)
    (iter : TryIter κ ν) : Result ε (Option (Except Unit (α × β)) × TryIter κ ν) := do
  if iter.begin < iter.endExclusive then
    let endExclusive := iter.endExclusive - 1
    let item ← readPair decodeKey decodeValue iter.entries endExclusive
    return (some item, {iter with endExclusive})
  else return (none, iter)

theorem try_iter_spec (entries : Entries κ ν) (fits : entries.length < 2^32) :
    (try_iter entries : Result ε (TryIter κ ν)) = .ok ⟨entries, 0, entries.length⟩ := by
  simp [try_iter, len_spec _ fits, Except.map, UInt32.toNat_ofNat_of_lt' fits]

theorem next_exhausted (decodeKey : κ → Except δ α) (decodeValue : ν → Except τ β)
    (iter : TryIter κ ν) (exhausted : iter.endExclusive ≤ iter.begin) :
    (iter.next decodeKey decodeValue : Result ε _) = .ok (none, iter) := by
  simp [TryIter.next, Nat.not_lt.mpr exhausted, Pure.pure, Except.pure]

theorem next_back_exhausted (decodeKey : κ → Except δ α) (decodeValue : ν → Except τ β)
    (iter : TryIter κ ν) (exhausted : iter.endExclusive ≤ iter.begin) :
    (iter.next_back decodeKey decodeValue : Result ε _) = .ok (none, iter) := by
  simp [TryIter.next_back, Nat.not_lt.mpr exhausted, Pure.pure, Except.pure]

theorem next_ordered (decodeKey : κ → Except δ α) (decodeValue : ν → Except τ β)
    (iter : TryIter κ ν) (beforeEnd : iter.begin < iter.endExclusive) (fits : iter.endExclusive ≤ iter.entries.length) :
    (iter.next decodeKey decodeValue : Result ε _) =
      .ok (some (
        ((decodeKey (iter.entries[iter.begin]'(by omega)).1).mapError (fun _ => ())).bind fun k =>
          ((decodeValue (iter.entries[iter.begin]'(by omega)).2).mapError (fun _ => ())).map (k, ·)),
        {iter with begin := iter.begin + 1}) := by
  simp [TryIter.next, beforeEnd, readPair, Host.MapModel.key_by_pos_spec, Host.MapModel.val_by_pos_spec,
    show iter.begin < iter.entries.length by omega, liftHost, Except.mapError, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem next_back_ordered (decodeKey : κ → Except δ α) (decodeValue : ν → Except τ β)
    (iter : TryIter κ ν) (beforeEnd : iter.begin < iter.endExclusive) (fits : iter.endExclusive ≤ iter.entries.length) :
    let index := iter.endExclusive - 1
    (iter.next_back decodeKey decodeValue : Result ε _) =
      .ok (some (
        ((decodeKey (iter.entries[index]'(by omega)).1).mapError (fun _ => ())).bind fun k =>
          ((decodeValue (iter.entries[index]'(by omega)).2).mapError (fun _ => ())).map (k, ·)),
        {iter with endExclusive := index}) := by
  simp [TryIter.next_back, beforeEnd, readPair, Host.MapModel.key_by_pos_spec,
    Host.MapModel.val_by_pos_spec, show iter.endExclusive - 1 < iter.entries.length by omega,
    liftHost, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

end SorobanLean.SDK.Map
