import SorobanLean.SDK.VecLaws
import SorobanLean.SDK.StorageCodecs
import SorobanLean.Host.FramePrng

/-!
Decoded vector construction and iteration for soroban-sdk 30.0.0, src/vec.rs.
Inputs to a Rust iterator are represented by their finite sequence of items.
The supplied conversion may fail. It and Clone are assumed free of other
observable effects, with Clone preserving the decoded value. Handles and the
environment are valid, allocations and charges succeed, and host memory
marshalling preserves encoded elements. This module does not establish those
premises or Rust correspondence.
-/
namespace SorobanLean.SDK.Vector
open SorobanLean.Host

/-- A clone and a view as Vec<Val> retain the old object, even across a
subsequent assignment to the original wrapper's object field. -/
def clone (values : List α) := values
def to_vals (values : List RuntimeVal) := values
def to_val (values : List RuntimeVal) := RuntimeVal.vector values

theorem to_val_roundtrip (values : List RuntimeVal) :
    try_from_val (to_val values) = .ok (to_vals values) := rfl

/-- from_array converts into a temporary buffer before making a single
vec_new_from_slice call. The length check is for the native HostVec. -/
def from_array (encode : α → Result β) (items : List α) : Result (List β) := do
  let buf ← items.mapM encode
  if buf.length < 2^32 then return buf else throw (.host .indexBounds)

def extend_from_array (encode : α → Result β) (xs : List β) (items : List α) :
    Result (List β) := do
  append xs (← from_array encode items)

/-- In contrast, Extend interleaves each conversion with one push_back. -/
def extend (encode : α → Result β) (xs : List β) : List α → Result (List β)
  | [] => .ok xs
  | item :: items => do
    let val ← encode item
    extend encode (← push_back xs val) items

def extend_from_slice (encode : α → Result β) (xs : List β) (items : List α) :=
  extend encode xs items

def from_iter (encode : α → Result β) (items : List α) := extend encode new items
def from_slice (encode : α → Result β) (items : List α) := extend_from_slice encode new items

variable {encode : α → Result β} {items : List α} {xs ys : List β}

theorem from_array_success (encoded : items.mapM encode = .ok ys) (room : ys.length < 2^32) :
    from_array encode items = .ok ys := by
  simp only [from_array, encoded, Bind.bind, Except.bind, room, ↓reduceIte]; rfl

theorem from_array_failed {err : Error} (failed : items.mapM encode = .error err) :
    from_array encode items = .error err := by
  simp [from_array, failed, Bind.bind, Except.bind]

theorem extend_from_array_spec (xs : List β) (encoded : items.mapM encode = .ok ys)
    (room : ys.length < 2^32) :
    extend_from_array encode xs items =
      if xs.length + ys.length < 2^32 then .ok (xs ++ ys) else .error (.host .arithDomain) := by
  rw [extend_from_array, from_array_success encoded room]
  change append xs ys = _
  unfold append
  rw [VectorModel.append_spec]
  split <;> rfl

theorem extend_spec (encoded : items.mapM encode = .ok ys) (fits : xs.length < 2^32) :
    extend encode xs items =
      if xs.length + ys.length < 2^32 then .ok (xs ++ ys) else .error (.host .indexBounds) := by
  induction items generalizing xs ys with
  | nil =>
    cases encoded
    simp [extend, fits]
  | cons item rest ih =>
    rw [List.mapM_cons] at encoded
    cases head : encode item <;> rw [head] at encoded
    · contradiction
    cases tail : rest.mapM encode <;> rw [tail] at encoded
    · contradiction
    cases encoded
    rw [extend, head]
    simp only [push_back, VectorModel.push_back_spec, List.length_cons]
    split
    · rename_i room
      rename_i val vals
      change extend encode (xs ++ [val]) rest = _
      rw [ih tail (by simpa using room)]
      simp only [List.length_append, List.length_cons, List.length_nil, List.append_assoc,
        List.cons_append, List.nil_append]
      split <;> split <;> try rfl
      all_goals omega
    · rw [ite_eq_right (by omega)]
      rfl

theorem from_iter_spec (encoded : items.mapM encode = .ok ys) (room : ys.length < 2^32) :
    from_iter encode items = .ok ys := by
  rw [from_iter, extend_spec encoded (by simp [new, VectorModel.new] : (new : List β).length < 2^32)]
  simp [new, VectorModel.new, room]

theorem construction_agrees (encoded : items.mapM encode = .ok ys) (room : ys.length < 2^32) :
    from_array encode items = from_slice encode items := by
  rw [from_array_success encoded room]
  exact (from_iter_spec encoded room).symm

/-- Prefix conversions and pushes succeed, then the first failing conversion
stops iteration. Nothing is assumed about conversion of the suffix. -/
theorem extend_failed {item : α} {err : Error} (rest : List α)
    (encoded : items.mapM encode = .ok ys) (room : xs.length + ys.length < 2^32)
    (failed : encode item = .error err) :
    extend encode xs (items ++ item :: rest) = .error err := by
  induction items generalizing xs ys with
  | nil =>
    cases encoded
    rw [List.nil_append, extend, failed]
    rfl
  | cons next tail ih =>
    rw [List.mapM_cons] at encoded
    cases h : encode next <;> rw [h] at encoded
    · contradiction
    cases t : tail.mapM encode <;> rw [t] at encoded
    · contradiction
    cases encoded
    simp only [List.length_cons] at room
    rw [List.cons_append, extend, h]
    simp only [push_back, VectorModel.push_back_spec, ite_eq_left (by omega : xs.length + 1 < 2^32)]
    rename_i v vs
    exact ih (xs := xs ++ [v]) t (by simp; omega)

/-- Read any position after constructing from a total encoder and its left inverse. -/
theorem try_get_from_iter (write : α → β) (read : β → Except ε α)
    (law : ∀ a, read (write a) = .ok a) (fits : items.length < 2^32) (index : UInt32) :
    (from_iter (fun a => .ok (write a)) items).bind (fun v => try_get read v index) =
      .ok (.ok items[index.toNat]?) := by
  have encoded : items.mapM (fun a => (Except.ok (write a) : Result β)) = .ok (items.map write) := by
    induction items with
    | nil => rfl
    | cons h t ih =>
      rw [List.mapM_cons, ih (by simp at fits; omega)]
      rfl
  have bound : (items.map write).length < 2^32 := by simpa
  rw [from_iter_spec encoded bound]
  change try_get read _ _ = _
  rw [try_get_spec _ _ _ bound, List.getElem?_map]
  cases items[index.toNat]? <;> simp [law, Except.map]

/-- UnwrappedIter turns a conversion error into a panic on that step. -/
def TryIter.next_unwrapped (decode : α → Except ε β) (it : TryIter α) :
    Result (Option β × TryIter α) := do
  let (value, nextIt) ← it.next decode
  match value with
  | none => return (none, nextIt)
  | some v => return (some (← unwrapConversion .conversionPanic v), nextIt)

theorem iter_conversion_failure (decode : α → Except ε β) (it : TryIter α) (err : ε)
    (beforeEnd : it.start < it.stop) (bounded : it.stop ≤ it.values.length)
    (fits : it.values.length < 2^32)
    (bad : decode (it.values[it.start]'(by omega)) = .error err) :
    it.next_unwrapped decode = .error .conversionPanic := by
  rw [TryIter.next_unwrapped, next_ordered decode it beforeEnd bounded fits, bad]
  rfl

theorem iter_snapshot (values : List α) (fits : values.length < 2^32)
    (it : TryIter α) (started : try_iter (clone values) = .ok it)
    (i : UInt32) (x : α) (inside : i.toNat < values.length) :
    it.values[i.toNat]? = some values[i.toNat] ∧
    set values i x = .ok (values.set i.toNat x) := by
  rw [clone, try_iter_spec values fits] at started
  cases started
  exact ⟨by simp [inside], set_inside inside⟩

/-- After snapshot acquisition, concat consumes rows in order. Decoding the
outer Vec<Vec<T>> checks each row's tag. Elements within a row stay raw. -/
def concatRows (acc : List RuntimeVal) : List RuntimeVal → Result (List RuntimeVal)
  | [] => .ok acc
  | row :: rest => do
    let chunk ← unwrapConversion .conversionPanic (try_from_val row)
    concatRows (← append acc chunk) rest

def concat (rows : List RuntimeVal) : Result (List RuntimeVal) := do
  let snapshot ← try_iter (clone rows)
  concatRows new snapshot.values

theorem concatRows_prefix (chunks : List (List RuntimeVal)) (suffix acc : List RuntimeVal)
    (room : acc.length + chunks.flatten.length < 2^32) :
    concatRows acc (chunks.map RuntimeVal.vector ++ suffix) =
      concatRows (acc ++ chunks.flatten) suffix := by
  induction chunks generalizing acc with
  | nil => simp
  | cons row rest ih =>
    rw [List.flatten_cons, List.length_append] at room
    rw [List.map_cons, List.cons_append, List.flatten_cons, ← List.append_assoc, concatRows]
    have joined : append acc row = .ok (acc ++ row) := by
      unfold append
      rw [VectorModel.append_spec, ite_eq_left (by omega)]
      rfl
    change ((append acc row).bind (fun a => concatRows a _)) = _
    rw [joined]
    exact ih _ (by rw [List.length_append]; omega)

theorem concat_spec (chunks : List (List RuntimeVal))
    (fits : chunks.length < 2^32) :
    concat (chunks.map RuntimeVal.vector) =
      if chunks.flatten.length < 2^32 then .ok chunks.flatten else .error (.host .arithDomain) := by
  rw [concat, clone, try_iter_spec _ (by simpa)]
  change concatRows [] (chunks.map RuntimeVal.vector) = _
  suffices ∀ acc : List RuntimeVal, acc.length < 2^32 →
      concatRows acc (chunks.map RuntimeVal.vector) =
        if acc.length + chunks.flatten.length < 2^32 then .ok (acc ++ chunks.flatten)
        else .error (.host .arithDomain) by
    simpa using this [] (by decide)
  clear fits
  induction chunks with
  | nil => intro acc h; simp [concatRows, h]
  | cons row rest ih =>
    intro acc bound
    rw [List.map_cons, concatRows, List.flatten_cons, List.length_append]
    change ((append acc row).bind (fun a => concatRows a _)) = _
    unfold append
    rw [VectorModel.append_spec]
    split
    · rename_i room
      change concatRows (acc ++ row) _ = _
      rw [ih _ (by simpa), List.length_append, List.append_assoc, Nat.add_assoc]
    · rw [ite_eq_right (by omega)]
      rfl

theorem concat_invalid_row (chunks : List (List RuntimeVal)) (bad : RuntimeVal)
    (suffix : List RuntimeVal) (wrongTag : try_from_val bad = .error ())
    (fits : chunks.length + (suffix.length + 1) < 2^32)
    (room : chunks.flatten.length < 2^32) :
    concat (chunks.map RuntimeVal.vector ++ bad :: suffix) = .error .conversionPanic := by
  rw [concat, clone, try_iter_spec _ (by simpa)]
  change concatRows [] (chunks.map RuntimeVal.vector ++ bad :: suffix) = _
  rw [concatRows_prefix _ _ _ (by simpa using room), concatRows, wrongTag]
  rfl

/-- The SDK view performs lazy element conversion. For rows genuinely
encoded with the supplied codec, concat and complete typed decoding agree
with flattening the input rows. -/
theorem concat_codec {τ : Type} (codec : StorageCodecs.ValCodec τ) (rows : List (List τ))
    (fits : rows.length < 2^32) (room : rows.flatten.length < 2^32) :
    (concat (rows.map codec.list.encode)).map (fun raw => codec.list.decode (to_val raw)) =
      .ok (.ok rows.flatten) := by
  let chunks := rows.map (List.map codec.encode)
  have shape : chunks.flatten = rows.flatten.map codec.encode := by
    simp [chunks, List.map_flatten]
  have encoded : rows.map codec.list.encode = chunks.map RuntimeVal.vector := by
    unfold chunks
    rw [List.map_map]
    rfl
  rw [encoded, concat_spec chunks (by simp [chunks, fits]), shape,
    ite_eq_left (by rw [List.length_map]; exact room)]
  exact congrArg Except.ok (codec.list.roundtrip rows.flatten)

theorem try_get_codec {τ : Type} (codec : StorageCodecs.ValCodec τ) (input : List τ)
    (fits : input.length < 2^32) (index : UInt32) :
    (from_slice (fun a => .ok (codec.encode a)) input).bind
      (fun raw => try_get codec.decode raw index) = .ok (.ok input[index.toNat]?) :=
  try_get_from_iter codec.encode codec.decode codec.roundtrip fits index

/-- Shuffling delegates to the current frame PRNG. A missing result denotes
an inconclusive run of the bounded rejection sampler. -/
def shuffle {α : Type} (c : FramePrng.Context) (values : List α) (fuel : Nat) :
    Option (FramePrng.Result (List α)) :=
  (FramePrng.shuffle c values.toArray fuel).map fun (r, d) => (r.map Array.toList, d)

def to_shuffled {α : Type} (c : FramePrng.Context) (values : List α) (fuel : Nat) :=
  shuffle c (clone values) fuel

private theorem prng_perm {α : Type} {s t : Prng.State} {xs ys : Array α} {fuel : Nat}
    (ok : Prng.shuffle s xs fuel = some (ys, t)) : ys.Perm xs := by
  unfold Prng.shuffle at ok
  generalize (List.range (xs.size - 1)).reverse = steps at ok
  induction steps generalizing xs s with
  | nil => cases ok; rfl
  | cons i steps ih =>
    simp only [List.forIn_cons] at ok
    obtain ⟨final, loop, out⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨step, body, remaining⟩ := Option.bind_eq_some_iff.mp loop
    obtain ⟨⟨j, next⟩, _, swapped⟩ := Option.bind_eq_some_iff.mp body
    dsimp only at swapped
    split at swapped
    · rename_i h
      cases swapped
      refine Array.Perm.trans (ih (s := next) ?_) (Array.swap_perm h.1 h.2)
      exact Option.bind_eq_some_iff.mpr ⟨final, remaining, out⟩
    · contradiction

private theorem frame_perm {α : Type} {c d : FramePrng.Context} {xs ys : Array α} {fuel : Nat}
    (ok : FramePrng.shuffle c xs fuel = some (.ok ys, d)) : ys.Perm xs := by
  unfold FramePrng.shuffle FramePrng.withCurrent at ok
  dsimp only at ok
  split at ok <;> (first | cases ok | split at ok <;> cases ok)
  all_goals rename_i h; exact prng_perm (Except.ok.inj h)

/-- All occurrences are preserved, including duplicate elements. This
property does not rely on any distributional claim about the PRNG. -/
theorem shuffle_perm {α : Type} {c d : FramePrng.Context} {values shuffled : List α} {fuel : Nat}
    (ok : shuffle c values fuel = some (.ok shuffled, d)) : shuffled.Perm values := by
  obtain ⟨⟨out, next⟩, h, done⟩ := Option.map_eq_some_iff.mp ok
  cases out with
  | error => cases done
  | ok result =>
    cases done
    simpa using (frame_perm h).toList

theorem to_shuffled_perm {α : Type} {c d : FramePrng.Context} {values shuffled : List α}
    {fuel : Nat} (ok : to_shuffled c values fuel = some (.ok shuffled, d)) :
    shuffled.Perm values := shuffle_perm ok

theorem shuffle_without_frame {α : Type} (base : Option Prng.State) (values : List α)
    (fuel : Nat) :
    shuffle ⟨base, []⟩ values fuel = some (.error (.hostError 2 7), ⟨base, []⟩) := rfl

end SorobanLean.SDK.Vector
#assert_module_standard_axioms
