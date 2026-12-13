import SorobanLean.Host.Refinement
import SorobanLean.Host.Meter

/-!
Protocol 30 bytes, for admitted guest arguments. The list specification
transcribes soroban-env-host 30.0.1 src/host.rs bytes_new through bytes_slice,
host/conversion.rs and the bounds checks in host/validity.rs. Error pairs
are from stellar-xdr 30.0.0 ScErrorType and ScErrorCode. The theorem covers
success, byte-domain errors and the modeled guest frame. This is a manual
reference, not extraction of Rust. Production metering, diagnostics, allocator
limits and VM trap behavior remain outside the statement.
-/
namespace SorobanLean.Host.BytesRefinement
open GuestAbi Value Refinement

inductive Op (B N : Type) where
  | new
  | len (b : B)
  | get (b : B) (i : N)
  | put (b : B) (i v : N)
  | del (b : B) (i : N)
  | push (b : B) (v : N)
  | pop (b : B)
  | front (b : B)
  | back (b : B)
  | insert (b : B) (i v : N)
  | append (b c : B)
  | slice (b : B) (i j : N)

abbrev U := BitVec 32

def Op.map (buf : B → C) (num : N → M) : Op B N → Op C M
  | .new => .new
  | .len b => .len (buf b)
  | .get b i => .get (buf b) (num i)
  | .put b i v => .put (buf b) (num i) (num v)
  | .del b i => .del (buf b) (num i)
  | .push b v => .push (buf b) (num v)
  | .pop b => .pop (buf b)
  | .front b => .front (buf b)
  | .back b => .back (buf b)
  | .insert b i v => .insert (buf b) (num i) (num v)
  | .append b c => .append (buf b) (buf c)
  | .slice b i j => .slice (buf b) (num i) (num j)

def code : Bytes.Error → HostError
  | .indexBounds => .hostError 4 1
  | .invalidInput => .hostError 4 2
  | .arithDomain => .hostError 8 0

def execute : Op ByteArray U → Except Bytes.Error RuntimeVal
  | .new => .ok (.bytes Bytes.new)
  | .len b => (Bytes.len b).map scalar
  | .get b i => (Bytes.get b i.toNat).map scalar
  | .put b i v => (Bytes.put b i.toNat v.toNat).map .bytes
  | .del b i => (Bytes.del b i.toNat).map .bytes
  | .push b v => (Bytes.push b v.toNat).map .bytes
  | .pop b => (Bytes.pop b).map .bytes
  | .front b => (Bytes.front b).map scalar
  | .back b => (Bytes.back b).map scalar
  | .insert b i v => (Bytes.insert b i.toNat v.toNat).map .bytes
  | .append b c => (Bytes.append b c).map .bytes
  | .slice b i j => (Bytes.slice b i.toNat j.toNat).map .bytes

/-- Both usize operands are converted to u32 before the checked addition. -/
def sumFits (a b : Nat) : Prop :=
  a ≤ 4294967295 ∧ b ≤ 4294967295 ∧ a + b ≤ 4294967295

instance (a b : Nat) : Decidable (sumFits a b) := by unfold sumFits; infer_instance

theorem sumFits_iff (a b : Nat) : sumFits a b ↔ a + b < 2 ^ 32 := by
  unfold sumFits
  omega

def readEntry : Option UInt8 → Except HostError RuntimeVal
  | none => .error (.hostError 4 1)
  | some v => .ok (scalar v.toNat)

/-- Bounds precede slice ordering. In contrast, the byte conversion in
bytes_insert precedes both the index check and the capacity check. -/
def reference : Op (List UInt8) U → Except HostError RuntimeVal
  | .new => .ok (asBytes [])
  | .len xs => ((Refinement.len xs).map scalar).mapError code
  | .get xs i => readEntry xs[i.toNat]?
  | .put xs i v => ((Refinement.put xs i.toNat v.toNat).map asBytes).mapError code
  | .del xs i =>
    if i.toNat ≥ xs.length then .error (.hostError 4 1)
    else .ok (asBytes (xs.take i.toNat ++ xs.drop (i.toNat + 1)))
  | .push xs v =>
    if v.toNat > 255 then .error (.hostError 8 0)
    else if sumFits xs.length 1 then .ok (asBytes (xs ++ [UInt8.ofNat v.toNat]))
    else .error (.hostError 8 0)
  | .pop xs =>
    if xs.getLast? = none then .error (.hostError 4 1)
    else .ok (asBytes xs.dropLast)
  | .front xs => readEntry xs.head?
  | .back xs => readEntry xs.getLast?
  | .insert xs i v =>
    if v.toNat > 255 then .error (.hostError 8 0)
    else if i.toNat > xs.length then .error (.hostError 4 1)
    else if sumFits xs.length 1 then .ok (asBytes (xs.insertIdx i.toNat (UInt8.ofNat v.toNat)))
    else .error (.hostError 8 0)
  | .append xs ys =>
    if sumFits xs.length ys.length then .ok (asBytes (xs ++ ys))
    else .error (.hostError 8 0)
  | .slice xs i j => ((Refinement.slice xs i.toNat j.toNat).map asBytes).mapError code

theorem readEntry_eq (b : ByteArray) (i : Nat) :
    ((Bytes.get b i).map scalar).mapError code = readEntry b.data.toList[i]? := by
  simp only [Bytes.get, Array.getElem?_toList]
  cases b.data[i]? <;> rfl

theorem execute_refines (op : Op ByteArray U) :
    (execute op).mapError code = reference (op.map (·.data.toList) id) := by
  cases op with
  | new => rfl
  | len b => exact congrArg (Except.mapError code) (Refinement.execute_refines .len b _ rfl)
  | get b i => exact readEntry_eq b i.toNat
  | front b =>
    simp only [Op.map, reference, List.head?_eq_getElem?]
    exact readEntry_eq b 0
  | back b =>
    simp only [Op.map, reference, List.getLast?_eq_getElem?, Array.length_toList, ByteArray.size_data]
    exact readEntry_eq b (b.size - 1)
  | put b i v => exact congrArg (Except.mapError code) (Refinement.execute_refines (.put i v) b _ rfl)
  | slice b i j => exact congrArg (Except.mapError code) (Refinement.execute_refines (.slice i j) b _ rfl)
  | del b i =>
    simp only [execute, Bytes.del, Op.map, id_eq, reference, Array.length_toList, ByteArray.size_data]
    split <;> split <;> try omega
    · simp [Except.map, Except.mapError, asBytes, ← List.eraseIdx_eq_take_drop_succ]
      apply Array.ext'; simp
    · rfl
  | push b v =>
    simp only [execute, Bytes.push, Op.map, id_eq, reference, Array.length_toList, ByteArray.size_data, sumFits_iff]
    split <;> split <;> try split
    all_goals first | omega | rfl | simp [Except.map, Except.mapError, asBytes]
    apply Array.ext'; simp
  | pop b =>
    simp only [execute, Bytes.pop, Op.map, reference, List.getLast?_eq_none_iff,
      ← List.length_eq_zero_iff, Array.length_toList, ByteArray.size_data]
    split
    · rfl
    · simp [Except.map, Except.mapError, asBytes]
      apply Array.ext'; simp
  | insert b i v =>
    simp only [execute, Bytes.insert, Op.map, id_eq, reference, Array.length_toList, ByteArray.size_data, sumFits_iff]
    repeat' first | rfl | omega | split
    simp [Except.map, Except.mapError, asBytes]
    apply Array.ext'; simp [Array.toList_insertIdx]
  | append b c =>
    simp only [execute, Bytes.append, Op.map, reference, Array.length_toList, ByteArray.size_data, sumFits_iff]
    split
    · simp [Except.map, Except.mapError, asBytes]
    · rfl

/-- Decode handles and scalar words in declaration order. -/
def decode (f : Frame) : Op Word Word → Except HostError (Op ByteArray U)
  | .new => .ok .new
  | .len b => return .len (← readBytes f b)
  | .get b i => return .get (← readBytes f b) (← readU32 f i)
  | .put b i v => return .put (← readBytes f b) (← readU32 f i) (← readU32 f v)
  | .del b i => return .del (← readBytes f b) (← readU32 f i)
  | .push b v => return .push (← readBytes f b) (← readU32 f v)
  | .pop b => return .pop (← readBytes f b)
  | .front b => return .front (← readBytes f b)
  | .back b => return .back (← readBytes f b)
  | .insert b i v => return .insert (← readBytes f b) (← readU32 f i) (← readU32 f v)
  | .append b c => return .append (← readBytes f b) (← readBytes f c)
  | .slice b i j => return .slice (← readBytes f b) (← readU32 f i) (← readU32 f j)

/-- Caller can reuse the same admitted handle in both operands of append. -/
abbrev Arg (f : Frame) := { p : Word × ByteArray // readBytes f p.1 = .ok p.2 }

def pack {f : Frame} (op : Op (Arg f) U) : Op Word Word := op.map (·.val.1) fromU32

theorem decode_pack {f : Frame} (op : Op (Arg f) U) :
    decode f (pack op) = .ok (op.map (·.val.2) id) := by
  have h (a : Arg f) : readBytes f a.val.1 = .ok a.val.2 := a.property
  cases op <;> simp only [decode, pack, Op.map, h, readU32_fromU32] <;> rfl

def call (f : Frame) (args : Op Word Word) : Except HostError (Word × Frame) := do
  let op ← decode f args
  let val ← (execute op).mapError code
  encode f val

def expected {f : Frame} (op : Op (Arg f) U) : Except HostError RuntimeVal :=
  reference (op.map (·.val.2.data.toList) id)

theorem call_refines {f : Frame} (op : Op (Arg f) U) :
    call f (pack op) = (expected op >>= encode f) := by
  have hm : (op.map (·.val.2) id).map (·.data.toList) id = op.map (·.val.2.data.toList) id := by
    cases op <;> rfl
  simp only [call, decode_pack, Bind.bind, Except.bind, execute_refines, hm, expected]

theorem call_error {f : Frame} (op : Op (Arg f) U) {e : HostError}
    (h : expected op = .error e) : call f (pack op) = .error e := by
  rw [call_refines, h]
  rfl

theorem call_success {f g : Frame} (op : Op (Arg f) U) {w : Word}
    (ok : call f (pack op) = .ok (w, g)) :
    Extends f g ∧ ∃ val, expected op = .ok val ∧ admit g w = .ok val := by
  rw [call_refines] at ok
  obtain ⟨val, href, enc⟩ := successfulBind ok
  exact ⟨encode_extends enc, val, href, encode_admit enc⟩

open Meter Budget

/-- src/host/metered_clone.rs charges a Vec/ScBytes header, heap and copy.
All byte lengths here are assumed to be XDR representable. -/
def copy (rates : Schedule) (n : Nat) : List Request :=
  [request rates .MemCpy (some 24), request rates .MemAlloc (some n.toUInt64),
   request rates .MemCpy (some n.toUInt64)]

/-- Ordinary guest path, after fuel and dispatch. Argument validation visits
each object before bytes_put, bytes_push and bytes_insert narrow the byte.
The body visits the object again only if that conversion succeeds.
Successful object results incur allocation, result check and export.
Assumes frame capacity, disabled diagnostics and successful marshalling. -/
def charges (r : Schedule) (op : Op ByteArray U) : List Request :=
  let check := [request r .VisitObject]
  let read := check ++ check
  let alloc := Meter.bytesNew.charges r
  match op with
  | .new => alloc
  | .len _ | .get .. | .front _ | .back _ => read
  | .put b i v =>
    if v.toNat ≥ 256 then check
    else read ++ copy r b.size ++ (if i.toNat < b.size then alloc else [])
  | .del b i =>
    if i.toNat < b.size then
      read ++ copy r b.size ++ [request r .MemCpy (some (b.size - i.toNat).toUInt64)] ++ alloc
    else read
  | .push b v =>
    if v.toNat ≥ 256 then check
    else if sumFits b.size 1 then read ++ copy r (b.size + 1) ++ alloc else read
  | .pop b =>
    read ++ copy r b.size ++ (if b.size = 0 then [] else alloc)
  | .insert b i v =>
    if v.toNat ≥ 256 then check
    else if i.toNat ≤ b.size ∧ sumFits b.size 1 then read ++ copy r (b.size + 1) ++ alloc
    else read
  | .append b c =>
    read ++ read ++ (if sumFits b.size c.size then copy r (b.size + c.size) ++ alloc else [])
  | .slice b i j =>
    if i.toNat ≤ j.toNat ∧ j.toNat ≤ b.size then
      read ++ copy r (j.toNat - i.toNat) ++ alloc
    else read

/-- Budget failures are tracked separately from errors returned by the
operation. The latter can be compared only if the modeled trace fits. -/
def metered {f : Frame} (op : Op (Arg f) U) : Meter.Call (Except HostError (Word × Frame)) :=
  ⟨fun r => charges r (op.map (·.val.2) id), fun _ => call f (pack op)⟩

theorem invoke_iff {f : Frame} (op : Op (Arg f) U) (r : Schedule) (fuel : UInt64)
    (s : State) (out : Except HostError (Word × Frame)) :
    ((metered op).invoke r fuel s).1 = .ok out ↔
      Fits s ((metered op).trace r fuel) ∧ (expected op >>= encode f) = out := by
  rw [Call.invoke_iff]
  change (_ ∧ call f (pack op) = out) ↔ _
  rw [call_refines]

theorem invoke_domain_error {f : Frame} (op : Op (Arg f) U) (r : Schedule) (fuel : UInt64)
    (s : State) {e : HostError} (h : expected op = .error e) :
    ((metered op).invoke r fuel s).1 = .ok (.error e) ↔ Fits s ((metered op).trace r fuel) := by
  rw [invoke_iff, h]
  exact and_iff_left rfl

theorem invoke_success {f g : Frame} (op : Op (Arg f) U) (r : Schedule) (fuel : UInt64)
    (s : State) {w : Word} (ok : ((metered op).invoke r fuel s).1 = .ok (.ok (w, g))) :
    Fits s ((metered op).trace r fuel) ∧ Extends f g ∧
      ∃ val, expected op = .ok val ∧ admit g w = .ok val := by
  obtain ⟨fits, success⟩ := (Meter.Call.invoke_iff _ _ _ _ _).mp ok
  exact ⟨fits, call_success op success⟩

end SorobanLean.Host.BytesRefinement
#assert_module_standard_axioms
