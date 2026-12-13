import SorobanLean.Host.Refinement
import SorobanLean.Host.VectorModel

/-!
Protocol 30 vector primitives with three representations. Typed guest
words are decoded to heterogeneous lists of RuntimeVal. The list-based
VectorModel is checked against an array specification for all operands.
Allocation and admission errors stay separate from vector errors. These
theorems cover the Lean models, without Rust extraction, charges, trap
promotion or a claim that two equal values have identical object handles.
-/
namespace SorobanLean.Host.VecRefinement

open GuestAbi Value

/-- Argument types distinguish VecObject, U32Val and arbitrary Val. -/
inductive Op (V I E : Type) where
  | new
  | len (v : V)
  | get (v : V) (i : I)
  | put (v : V) (i : I) (x : E)
  | del (v : V) (i : I)
  | front (v : V)
  | back (v : V)
  | pushFront (v : V) (x : E)
  | pushBack (v : V) (x : E)
  | popFront (v : V)
  | popBack (v : V)
  | insert (v : V) (i : I) (x : E)
  | append (v w : V)
  | slice (v : V) (start stop : I)

abbrev GuestOp := Op Word Word Word
abbrev Decoded := Op (List RuntimeVal) (BitVec 32) RuntimeVal
abbrev SpecOp := Op (Array RuntimeVal) Nat RuntimeVal
abbrev Outcome := Except VectorModel.Error RuntimeVal

def toSpec : Decoded → SpecOp
  | .new => .new
  | .len v => .len v.toArray
  | .get v i => .get v.toArray i.toNat
  | .put v i x => .put v.toArray i.toNat x
  | .del v i => .del v.toArray i.toNat
  | .front v => .front v.toArray
  | .back v => .back v.toArray
  | .pushFront v x => .pushFront v.toArray x
  | .pushBack v x => .pushBack v.toArray x
  | .popFront v => .popFront v.toArray
  | .popBack v => .popBack v.toArray
  | .insert v i x => .insert v.toArray i.toNat x
  | .append v w => .append v.toArray w.toArray
  | .slice v i j => .slice v.toArray i.toNat j.toNat

def execute : Decoded → Outcome
  | .new => .ok (.vector VectorModel.new)
  | .len v => (VectorModel.len v).map Refinement.scalar
  | .get v i => VectorModel.get v i.toNat
  | .put v i x => (VectorModel.put v i.toNat x).map .vector
  | .del v i => (VectorModel.del v i.toNat).map .vector
  | .front v => VectorModel.front v
  | .back v => VectorModel.back v
  | .pushFront v x => (VectorModel.pushFront v x).map .vector
  | .pushBack v x => (VectorModel.pushBack v x).map .vector
  | .popFront v => (VectorModel.popFront v).map .vector
  | .popBack v => (VectorModel.popBack v).map .vector
  | .insert v i x => (VectorModel.insert v i.toNat x).map .vector
  | .append v w => (VectorModel.append v w).map .vector
  | .slice v i j => (VectorModel.slice v i.toNat j.toNat).map .vector

private def wrap (v : Array RuntimeVal) : Outcome := .ok (.vector v.toList)

private def atIndex (v : Array RuntimeVal) (i : Nat) : Outcome :=
  match v[i]? with
  | some x => .ok x
  | none => .error .indexBounds

def reference : SpecOp → Outcome
  | .new => wrap #[]
  | .len v =>
    if v.size ≤ 4294967295 then .ok (.u32 (BitVec.ofNat 32 v.size)) else .error .arithDomain
  | .get v i => atIndex v i
  | .put v i x =>
    if h : i < v.size then wrap (v.set i x h) else .error .indexBounds
  | .del v i =>
    if h : i < v.size then wrap (v.eraseIdx i h) else .error .indexBounds
  | .front v => atIndex v 0
  | .back v => atIndex v (v.size - 1)
  | .pushFront v x =>
    if v.size < 4294967295 then wrap (#[x] ++ v) else .error .indexBounds
  | .pushBack v x =>
    if v.size < 4294967295 then wrap (v.push x) else .error .indexBounds
  | .popFront v =>
    if v.size = 0 then .error .indexBounds else wrap (v.extract 1 v.size)
  | .popBack v =>
    if v.size = 0 then .error .indexBounds else wrap v.pop
  | .insert v i x =>
    if h : i ≤ v.size ∧ v.size < 4294967295 then wrap (v.insertIdx i x h.1)
    else .error .indexBounds
  | .append v w =>
    if v.size + w.size ≤ 4294967295 then wrap (v ++ w) else .error .arithDomain
  | .slice v i j =>
    if v.size < max i j then .error .indexBounds
    else if j < i then .error .invalidInput
    else wrap (v.extract i j)

private theorem insert_list (v : List α) (x : α) (i : Nat) (h : i ≤ v.length) :
    v.insertIdx i x = v.take i ++ x :: v.drop i := by
  induction v generalizing i with
  | nil => have : i = 0 := by simpa using h
           subst i
           rfl
  | cons y ys ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg (List.cons y) (ih i (by simpa using h))

private theorem get_atIndex (v : List RuntimeVal) (i : Nat) :
    VectorModel.get v i = atIndex v.toArray i := by
  simp only [VectorModel.get, atIndex, List.getElem?_toArray]
  cases v[i]? <;> rfl

theorem decoded_eq (op : Decoded) : execute op = reference (toSpec op) := by
  cases op with
  | new => rfl
  | len v =>
    simp only [execute, reference, toSpec, VectorModel.len, List.size_toArray]
    split <;> split <;> first | rfl | omega
  | get v i => exact get_atIndex _ _
  | front v => exact (VectorModel.front_spec v).trans (get_atIndex _ _)
  | back v =>
    simp only [execute, reference, toSpec, VectorModel.back_spec, List.size_toArray, get_atIndex]
  | put v i x =>
    simp only [execute, reference, toSpec, VectorModel.put, List.size_toArray]
    split <;> simp_all [wrap, Except.map]
  | del v i =>
    simp only [execute, reference, toSpec, VectorModel.del, List.size_toArray]
    split <;> simp_all [wrap, Except.map]
  | pushFront v x =>
    simp only [execute, reference, toSpec, VectorModel.pushFront, List.size_toArray]
    split <;> split <;> first | omega | simp [wrap, Except.map]
  | pushBack v x =>
    simp only [execute, reference, toSpec, VectorModel.pushBack, List.size_toArray]
    split <;> split <;> first | omega | simp [wrap, Except.map]
  | popFront v =>
    cases v <;> simp [execute, reference, toSpec, VectorModel.popFront, wrap, Except.map,
      List.extract_eq_take_drop]
  | popBack v =>
    simp only [execute, reference, toSpec, VectorModel.popBack, List.size_toArray,
      List.isEmpty_iff_length_eq_zero]
    split <;> simp [wrap, Except.map]
  | insert v i x =>
    simp only [execute, reference, toSpec, VectorModel.insert, List.size_toArray]
    split <;> split <;> first | omega | rfl | skip
    simp [wrap, Except.map, insert_list v x i.toNat (by omega)]
  | append v w =>
    simp only [execute, reference, toSpec, VectorModel.append, List.size_toArray]
    split <;> split <;> first | omega | simp [wrap, Except.map]
  | slice v i j =>
    simp only [execute, reference, toSpec, VectorModel.slice, List.size_toArray, Bytes.checkSliceBounds]
    split <;> split <;> first | omega | skip
    all_goals repeat' first | omega | split
    all_goals simp [wrap, Except.map, List.extract_eq_take_drop]

theorem execute_refines : Refinement.Refines (fun impl spec => toSpec impl = spec)
    id execute reference := fun op _ h => h ▸ decoded_eq op

theorem len_exact (v : List RuntimeVal) (n : Nat) (ok : VectorModel.len v = .ok n) :
    (BitVec.ofNat 32 n).toNat = v.length := by
  obtain ⟨bound, rfl⟩ := (VectorModel.len_spec _ _).mp ok
  exact Nat.mod_eq_of_lt bound

def readVec (f : Frame) (w : Word) : Except HostError (List RuntimeVal) := do
  let .val (.vector xs) ← admitArg f "VecObject" w | .error .invalidValue
  return xs

def readVal (f : Frame) (w : Word) : Except HostError RuntimeVal := do
  let .val x ← admitArg f "Val" w | .error .invalidValue
  return x

def readOp (f : Frame) : GuestOp → Except HostError Decoded
  | .new => .ok .new
  | .len v => return .len (← readVec f v)
  | .get v i => return .get (← readVec f v) (← Refinement.readU32 f i)
  | .put v i x => return .put (← readVec f v) (← Refinement.readU32 f i) (← readVal f x)
  | .del v i => return .del (← readVec f v) (← Refinement.readU32 f i)
  | .front v => return .front (← readVec f v)
  | .back v => return .back (← readVec f v)
  | .pushFront v x => return .pushFront (← readVec f v) (← readVal f x)
  | .pushBack v x => return .pushBack (← readVec f v) (← readVal f x)
  | .popFront v => return .popFront (← readVec f v)
  | .popBack v => return .popBack (← readVec f v)
  | .insert v i x => return .insert (← readVec f v) (← Refinement.readU32 f i) (← readVal f x)
  | .append v w => return .append (← readVec f v) (← readVec f w)
  | .slice v i j => return .slice (← readVec f v) (← Refinement.readU32 f i) (← Refinement.readU32 f j)

def call (f : Frame) (op : GuestOp) : Except HostError (Except VectorModel.Error (Word × Frame)) := do
  let command ← readOp f op
  match execute command with
  | .error e => return .error e
  | .ok value => return .ok (← encode f value)

theorem call_refines {f : Frame} {op : GuestOp} {cmd : Decoded}
    (admitted : readOp f op = .ok cmd) :
    call f op =
      match reference (toSpec cmd) with
      | .error e => .ok (.error e)
      | .ok value => (encode f value).map Except.ok := by
  simp only [call, admitted, Bind.bind, Except.bind, decoded_eq]
  cases reference (toSpec cmd) with
  | error => rfl
  | ok v => cases encode f v <;> rfl

theorem call_invalid {f : Frame} {op : GuestOp} {e : HostError}
    (bad : readOp f op = .error e) : call f op = .error e := by
  rw [call, bad]
  rfl

/-- A successful guest result provides both the complete array-level outcome
and a proof that it is readable in a frame extending the caller's frame. -/
theorem call_success {f g : Frame} {op : GuestOp} {result : Word}
    (ok : call f op = .ok (.ok (result, g))) :
    Extends f g ∧ ∃ cmd value, readOp f op = .ok cmd ∧
      reference (toSpec cmd) = .ok value ∧ admit g result = .ok value := by
  cases h : readOp f op with
  | error e => rw [call_invalid h] at ok; contradiction
  | ok cmd =>
    rw [call_refines h] at ok
    split at ok
    · cases ok
    next value hv =>
      cases enc : encode f value with
      | error e => rw [enc] at ok; contradiction
      | ok pair =>
        rw [enc] at ok
        cases ok
        exact ⟨encode_extends enc, cmd, value, rfl, hv, encode_admit enc⟩

private theorem export_tag {f g : Frame} {w a : Word}
    (ok : exportVal f a = .ok (w, g)) : rawTag w = rawTag a := by
  unfold exportVal at ok
  repeat' first | contradiction | split at ok
  all_goals cases ok <;> simp

theorem box_readVec {f g : Frame} {w : Word} {v : List RuntimeVal}
    (ok : box f (.vector v) = .ok (w, g)) : readVec g w = .ok v := by
  have ha := box_admit ok
  have ht : rawTag w = 75 := by
    unfold box at ok
    split at ok
    · simpa only [rawTag_packFields, objectTag] using export_tag ok
    · contradiction
  change (do
    let .val (.vector xs) ← (if accepts "VecObject" (rawTag w) then
      (admit g w).map Argument.val else .error .invalidValue) | .error .invalidValue
    pure xs) = Except.ok v
  rw [ht, ha]
  rfl

theorem readVal_u32 (f : Frame) (x : BitVec 32) :
    readVal f (fromU32 x) = .ok (.u32 x) := by
  have h : admit f (fromU32 x) = .ok (.u32 x) :=
    encode_admit (f := f) (v := .u32 x) rfl
  change (do
    let .val y ← (if accepts "Val" (rawTag (fromU32 x)) then
      (admit f (fromU32 x)).map Argument.val else .error .invalidValue) | .error .invalidValue
    pure y) = Except.ok (.u32 x)
  rw [h, fromU32, rawTag_packFields]
  rfl

/-- An exported vector and two arbitrary u32 words give an exact guest
equation, even for an index outside the vector. -/
theorem put_u32 {f g : Frame} {w : Word} {v : List RuntimeVal}
    (ok : box f (.vector v) = .ok (w, g)) (i x : BitVec 32) :
    call g (.put w (fromU32 i) (fromU32 x)) =
      if i.toNat < v.length then
        (box g (.vector (v.set i.toNat (.u32 x)))).map Except.ok
      else .ok (.error .indexBounds) := by
  have h : readOp g (.put w (fromU32 i) (fromU32 x)) = .ok (.put v i (.u32 x)) := by
    simp only [readOp, box_readVec ok, Refinement.readU32_fromU32, readVal_u32]
    rfl
  rw [call_refines h, ← decoded_eq]
  simp only [execute, VectorModel.put]
  by_cases bound : i.toNat < v.length <;> simp only [bound, ↓reduceIte] <;> rfl

end SorobanLean.Host.VecRefinement
#assert_module_standard_axioms
