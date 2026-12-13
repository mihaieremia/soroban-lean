import SorobanLean.Host.GuestAbi

/-!
Byte-buffer refinement at two model boundaries. The reference uses lists and
natural numbers. The implementation uses Host.Bytes and the frame uses
GuestAbi marshalling. Byte-operation errors remain distinct from ABI errors.
These are universal Lean model results, with no extracted Rust host theorem,
metering, allocator failure or VM trap correspondence.
-/
namespace SorobanLean.Host.Refinement

open GuestAbi Value

/-- Two commands refine one another under a representation relation if
each related input yields the same observable result, including errors. -/
def Refines (rel : α → β → Prop) (observe : γ → δ) (impl : α → γ) (spec : β → δ) : Prop :=
  ∀ a b, rel a b → observe (impl a) = spec b

theorem Refines.compose {rel : α → β → Prop} {obs : γ → δ}
    {impl : α → γ} {spec : β → δ} (h : Refines rel obs impl spec)
    (view : δ → ε) : Refines rel (view ∘ obs) impl (view ∘ spec) :=
  fun a b r => congrArg view (h a b r)

def represents (b : ByteArray) (xs : List UInt8) : Prop := b.data.toList = xs

def len (xs : List UInt8) : Except Bytes.Error Nat :=
  if xs.length ≤ 4294967295 then .ok xs.length else .error .arithDomain

def get (xs : List UInt8) (i : Nat) : Except Bytes.Error Nat :=
  match xs[i]? with
  | none => .error .indexBounds
  | some x => .ok x.toNat

def put (xs : List UInt8) (i v : Nat) : Except Bytes.Error (List UInt8) :=
  if v ≤ 255 then
    match xs[i]? with
    | none => .error .indexBounds
    | some _ => .ok (xs.set i (UInt8.ofNat v))
  else .error .arithDomain

def slice (xs : List UInt8) (i j : Nat) : Except Bytes.Error (List UInt8) :=
  if xs.length < max i j then .error .indexBounds
  else if j < i then .error .invalidInput
  else .ok ((xs.drop i).take (j - i))

def contents (result : Except Bytes.Error ByteArray) :=
  result.map (fun b => b.data.toList)

theorem len_refines : Refines represents id Bytes.len len := by
  rintro b xs rfl
  simp only [id_eq, Bytes.len, len, Array.length_toList, ByteArray.size_data]
  split <;> split <;> first | rfl | omega

theorem get_refines (i : Nat) : Refines represents id (Bytes.get · i) (get · i) := by
  rintro b xs rfl
  simp only [id_eq, Bytes.get, get, Array.getElem?_toList]
  cases b.data[i]? <;> rfl

theorem put_refines (i v : Nat) :
    Refines represents contents (Bytes.put · i v) (put · i v) := by
  rintro b xs rfl
  by_cases hv : 256 ≤ v
  · simp [Bytes.put, put, hv, show ¬v ≤ 255 by omega, contents, Except.map]
  by_cases hi : i < b.size
  · have h : i < b.data.toList.length := by simpa
    simp only [Bytes.put, put, show ¬ v ≥ 256 from hv, hi, show v ≤ 255 by omega,
      ↓reduceIte, getElem?_pos b.data.toList i h, contents, Except.map, Array.toList_setIfInBounds]
  · have h : b.data.toList.length ≤ i := by simpa using Nat.le_of_not_gt hi
    simp only [Bytes.put, put, show ¬ v ≥ 256 from hv, hi, show v ≤ 255 by omega,
      ↓reduceIte, getElem?_neg b.data.toList i (Nat.not_lt.mpr h), contents, Except.map]

theorem slice_refines (i j : Nat) :
    Refines represents contents (Bytes.slice · i j) (slice · i j) := by
  rintro b xs rfl
  simp only [Bytes.slice, Bytes.checkSliceBounds, slice, Array.length_toList, ByteArray.size_data]
  by_cases outside : b.size < max i j
  · simp [outside, show ¬(i ≤ b.size ∧ j ≤ b.size) by omega, contents, Except.map]
  simp only [outside, show i ≤ b.size ∧ j ≤ b.size by omega, ↓reduceIte]
  by_cases rev : j < i <;>
    simp [rev, show i ≤ j ↔ ¬j < i by omega, contents, Except.map,
      Array.toList_extract, List.extract_eq_take_drop]

/-- Commands carry either VM words or admitted u32 operands. -/
inductive Op (α : Type) where
  | len
  | get (index : α)
  | put (index value : α)
  | slice (first stop : α)

def words : Op (BitVec 32) → Op Word
  | .len => .len
  | .get i => .get (fromU32 i)
  | .put i v => .put (fromU32 i) (fromU32 v)
  | .slice i j => .slice (fromU32 i) (fromU32 j)

def readU32 (f : Frame) (w : Word) : Except HostError (BitVec 32) := do
  let .val (.u32 x) ← admitArg f "U32Val" w | .error .invalidValue
  return x

def readBytes (f : Frame) (w : Word) : Except HostError ByteArray := do
  let .val (.bytes b) ← admitArg f "BytesObject" w | .error .invalidValue
  return b

def readOp (f : Frame) : Op Word → Except HostError (Op (BitVec 32))
  | .len => .ok .len
  | .get i => return .get (← readU32 f i)
  | .put i v => return .put (← readU32 f i) (← readU32 f v)
  | .slice i j => return .slice (← readU32 f i) (← readU32 f j)

theorem readU32_fromU32 (f : Frame) (x : BitVec 32) :
    readU32 f (fromU32 x) = .ok x := by
  have h : admit f (fromU32 x) = .ok (.u32 x) :=
    encode_admit (f := f) (v := .u32 x) rfl
  change (do
    let .val (.u32 y) ← (if accepts "U32Val" (rawTag (fromU32 x)) then
      (admit f (fromU32 x)).map Argument.val else .error .invalidValue) | .error .invalidValue
    pure y) = Except.ok x
  rw [h, fromU32, rawTag_packFields]
  rfl

theorem readOp_words (f : Frame) (op : Op (BitVec 32)) : readOp f (words op) = .ok op := by
  cases op <;> simp only [readOp, words, readU32_fromU32] <;> rfl

def scalar (x : Nat) : RuntimeVal := .u32 (BitVec.ofNat 32 x)

def execute (b : ByteArray) : Op (BitVec 32) → Except Bytes.Error RuntimeVal
  | .len => (Bytes.len b).map scalar
  | .get i => (Bytes.get b i.toNat).map scalar
  | .put i v => (Bytes.put b i.toNat v.toNat).map .bytes
  | .slice i j => (Bytes.slice b i.toNat j.toNat).map .bytes

def asBytes (xs : List UInt8) : RuntimeVal := .bytes ⟨xs.toArray⟩

def reference (xs : List UInt8) : Op (BitVec 32) → Except Bytes.Error RuntimeVal
  | .len => (len xs).map scalar
  | .get i => (get xs i.toNat).map scalar
  | .put i v => (put xs i.toNat v.toNat).map asBytes
  | .slice i j => (slice xs i.toNat j.toNat).map asBytes

theorem contents_bytes (r : Except Bytes.Error ByteArray) :
    (contents r).map asBytes = r.map .bytes := by
  cases r <;> simp [contents, asBytes, Except.map]

theorem execute_refines (op : Op (BitVec 32)) :
    Refines represents id (execute · op) (reference · op) := by
  intro b xs h
  cases op with
  | len => exact congrArg (Except.map scalar) (len_refines b xs h)
  | get i => exact congrArg (Except.map scalar) (get_refines i.toNat b xs h)
  | put i v => simp only [id_eq, execute, reference, ← put_refines i.toNat v.toNat b xs h, contents_bytes]
  | slice i j => simp only [id_eq, execute, reference, ← slice_refines i.toNat j.toNat b xs h, contents_bytes]

/-- Admission and allocation errors are separate from decoded byte errors. -/
def call (f : Frame) (handle : Word) (op : Op Word) :
    Except HostError (Except Bytes.Error (Word × Frame)) := do
  let b ← readBytes f handle
  let command ← readOp f op
  match execute b command with
  | .error e => return .error e
  | .ok value => return .ok (← encode f value)

theorem call_refines {f : Frame} {handle : Word} {b : ByteArray}
    (admitted : readBytes f handle = .ok b) (op : Op (BitVec 32)) :
    call f handle (words op) =
      match reference b.data.toList op with
      | .error e => .ok (.error e)
      | .ok value => (encode f value).map Except.ok := by
  have eq := execute_refines op b b.data.toList rfl
  rw [id_eq] at eq
  simp only [call, admitted, readOp_words, Bind.bind, Except.bind, eq]
  cases reference b.data.toList op with
  | error => rfl
  | ok v => cases encode f v <;> rfl

/-- Successful scalar results fit their guest representation without truncation. -/
theorem scalar_exact (xs : List UInt8) (i n : Nat)
    (ok : len xs = .ok n ∨ get xs i = .ok n) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  rcases ok with h | h
  · unfold len at h
    split at h <;> first | contradiction | cases h; omega
  · unfold get at h
    split at h
    · contradiction
    next x _ =>
      cases h
      have := x.toNat_lt
      omega

/-- Successful calls return the specified decoded value and extend the frame,
so objects already reachable through the old frame remain valid. -/
theorem call_success {f g : Frame} {handle result : Word} {b : ByteArray}
    (admitted : readBytes f handle = .ok b) (op : Op (BitVec 32))
    (ok : call f handle (words op) = .ok (.ok (result, g))) :
    Extends f g ∧ ∃ value, reference b.data.toList op = .ok value ∧
      admit g result = .ok value := by
  rw [call_refines admitted] at ok
  split at ok
  · cases ok
  next v hv =>
    cases h : encode f v with
    | error e => rw [h] at ok; contradiction
    | ok pair =>
      rw [h] at ok
      cases ok
      exact ⟨encode_extends h, v, hv, encode_admit h⟩

private theorem export_tag {f g : Frame} {w a : Word}
    (ok : exportVal f a = .ok (w, g)) : rawTag w = rawTag a := by
  unfold exportVal at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok <;> simp

/-- A byte handle freshly allocated by the ABI can be passed directly to call. -/
theorem box_readBytes {f g : Frame} {w : Word} {b : ByteArray}
    (ok : box f (.bytes b) = .ok (w, g)) : readBytes g w = .ok b := by
  have ha := box_admit ok
  have ht : rawTag w = 72 := by
    unfold box at ok
    split at ok
    · simpa only [rawTag_packFields, objectTag] using export_tag ok
    · contradiction
  change (do
    let .val (.bytes x) ← (if accepts "BytesObject" (rawTag w) then
      (admit g w).map Argument.val else .error .invalidValue) | .error .invalidValue
    pure x) = Except.ok b
  rw [ht, ha]
  rfl

end SorobanLean.Host.Refinement
#assert_module_standard_axioms
