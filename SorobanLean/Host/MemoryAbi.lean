import SorobanLean.Host.GuestAbi

/-!
Protocol 30.0.1 linear memory at the decoded host boundary. See host.rs,
host/mem_helper.rs, host/data_helper.rs and vm.rs. The current frame exists.
A non-VM frame and a VM without a memory export are distinct error paths.
Assume successful metering and allocation, admitted input objects and the
64-bit host layout. Effects describe memory on return from the helper, before
any enclosing VM trap discards the frame. Encoders cannot mutate guest memory.
-/
namespace SorobanLean.Host.MemoryAbi

open Guest (Result)
open Value (Word)

inductive Frame where
  | nonVm
  | missing
  | active (memory : ByteArray)

/-- Some argument checks occur after get_mem_fn_args but before get_memory. -/
def access (frame : Frame) (check : Result Unit := .ok ()) : Result ByteArray :=
  match frame with
  | .nonVm => .error (.hostError 1 7)
  | .missing => check >>= fun _ => .error (.hostError 1 3)
  | .active mem => check >>= fun _ => .ok mem

def bytesNew (frame : Frame) (pos len : UInt32) : Result ByteArray := do
  Guest.bytesNew (← access frame) pos len

def stringNew := bytesNew

def symbolNew (frame : Frame) (pos len : UInt32) : Result ByteArray := do
  Guest.symbolNew (← access frame) pos len

/-- Continue scanning after the first match, stopping on invalid memory without
allocating an array proportional to an untrusted count. -/
private def scan (mem symbol : ByteArray) (pos index : Nat) (found : Option Nat) :
    Nat → Result Nat
  | 0 => match found with
    | none => .error (.hostError 8 3)
    | some i => .ok i
  | n + 1 => do
    let bytes ← Guest.readSlice mem pos
    let next := if found.isNone && bytes == symbol then some index else found
    scan mem symbol (pos + 8) (index + 1) next n

def symbolIndex (frame : Frame) (symbol : ByteArray) (pos len : UInt32) : Result Nat := do
  scan (← access frame) symbol pos.toNat 0 none len.toNat

def extent (start : UInt32) (size : Nat) : Result Unit :=
  if start.toNat + size ≥ 2^32 then .error (.hostError 8 0) else .ok ()

def copyFrom (frame : Frame) (obj : ByteArray) (dst src len : UInt32) : Result ByteArray := do
  Guest.copyFrom (← access frame (extent dst len.toNat)) obj dst src len

/-- All object checks precede the VM write. Failure leaves memory unchanged. -/
def copyTo (frame : Frame) (obj : ByteArray) (src dst len : UInt32) : Frame × Result Unit :=
  let check : Result Unit := do
    extent src len.toNat
    if src.toNat + len.toNat > obj.size then .error (.hostError 4 1) else .ok ()
  match access frame check >>= fun mem => Guest.copyTo mem obj src dst len with
  | .error e => (frame, .error e)
  | .ok mem => (.active mem, .ok ())

theorem copyTo_failure {frame obj src dst len e}
    (h : (copyTo frame obj src dst len).2 = .error e) :
    (copyTo frame obj src dst len).1 = frame := by
  unfold copyTo at *
  dsimp only at *
  split <;> simp_all

/-- A successful conversion advances the object table before the next value.
Failure leaves previous conversions and writes visible to the helper's caller. -/
abbrev Encoder (σ : Type) := σ → Word → Result (Word × σ)

structure Packed (σ : Type) where
  words : List Word
  table : σ
  result : Result Unit

def pack (encode : Encoder σ) (table : σ) : List Word → Packed σ
  | [] => ⟨[], table, .ok ()⟩
  | v :: vs =>
    match encode table v with
    | .error e => ⟨[], table, .error e⟩
    | .ok (word, table') =>
      let tail := pack encode table' vs
      { tail with words := word :: tail.words }

theorem pack_count (encode : Encoder σ) (table : σ) (values : List Word) :
    let p := pack encode table values
    p.words.length ≤ values.length ∧ (p.result = .ok () ↔ p.words.length = values.length) := by
  induction values generalizing table with
  | nil => simp [pack]
  | cons v vs ih =>
    simp only [pack]
    split
    · simp
    next _ table' _ => simpa using ih table'

def wordBytes (words : List Word) : ByteArray :=
  ⟨((LinearMemory.encode words).map UInt8.ofBitVec).toArray⟩

@[simp] theorem wordBytes_size (words : List Word) :
    (wordBytes words).size = words.length * 8 := by
  simp [wordBytes, ← ByteArray.size_data, LinearMemory.encode_length]

structure Effect (σ : Type) where
  frame : Frame
  table : σ
  result : Result Unit

def write (encode : Encoder σ) (table : σ) (mem : ByteArray) (pos : UInt32)
    (values : List Word) : Effect σ :=
  let stop := pos.toNat + values.length * 8
  if stop ≥ 2^32 then ⟨.active mem, table, .error (.hostError 8 0)⟩
  else if stop > mem.size then ⟨.active mem, table, .error (.hostError 1 1)⟩
  else
    let p := pack encode table values
    ⟨.active (Bytes.replace mem pos.toNat (wordBytes p.words)), p.table, p.result⟩

/-- Includes traps. Every write preserves memory size and the bytes outside
the successfully translated prefix, even if a later conversion fails. -/
theorem write_frame (encode : Encoder σ) (table : σ) (mem : ByteArray) (pos : UInt32)
    (values : List Word) :
    ∃ out, (write encode table mem pos values).frame = .active out ∧
      out.size = mem.size ∧ ∀ i : Nat,
      (i < pos.toNat ∨ pos.toNat + (pack encode table values).words.length * 8 ≤ i) →
      out.data[i]? = mem.data[i]? := by
  unfold write
  dsimp only
  split
  · exact ⟨mem, rfl, rfl, fun _ _ => rfl⟩
  split
  · exact ⟨mem, rfl, rfl, fun _ _ => rfl⟩
  have count := (pack_count encode table values).1
  refine ⟨_, rfl, ?_, ?_⟩
  · rw [Bytes.replace_size, wordBytes_size]
    omega
  · intro i hi
    rcases hi with h | h
    · exact Bytes.replace_prefix _ _ h (by omega)
    · apply Bytes.replace_suffix
      rw [wordBytes_size]
      exact h

theorem write_prefix (encode : Encoder σ) (table : σ) (mem : ByteArray) (pos : UInt32)
    (values : List Word)
    (fit : pos.toNat + values.length * 8 < 2^32)
    (bound : pos.toNat + values.length * 8 ≤ mem.size) :
    let p := pack encode table values
    let w := write encode table mem pos values
    w.table = p.table ∧ w.result = p.result ∧ ∃ out, w.frame = .active out ∧
      ∀ i : Nat, i < p.words.length * 8 →
      out.data[pos.toNat + i]? = (wordBytes p.words).data[i]? := by
  simp only [write, Nat.not_le.mpr fit, Nat.not_lt.mpr bound, ↓reduceIte]
  refine ⟨trivial, trivial, _, rfl, ?_⟩
  intro i hi
  apply Bytes.replace_slice_byte
  rwa [wordBytes_size]

def vecUnpackWith (frame : Frame) (pos count : UInt32) (values : List Word)
    (encode : Encoder σ) (table : σ) : Effect σ :=
  let check := if values.length ≠ count.toNat then .error (.hostError 4 9)
               else extent pos (count.toNat * 8)
  match access frame check with
  | .error e => ⟨frame, table, .error e⟩
  | .ok mem => write encode table mem pos values

/-- Vector and map objects below retain their absolute Val words. This
preserves the distinction between boxed and immediate representations. -/
abbrev Fields := List (ByteArray × Word)

def vecUnpack (frame : Frame) (table : GuestAbi.Frame) (values : List Word)
    (pos count : UInt32) : Effect GuestAbi.Frame :=
  vecUnpackWith frame pos count values GuestAbi.exportVal table

private def decode : Nat → List Endian.Byte → List Word
  | 0, _ => []
  | n + 1, bytes =>
    BitVec.ofNat 64 (Endian.assembleLE (bytes.take 8)) :: decode n (bytes.drop 8)

theorem decode_bytes (words : List Word) :
    decode words.length ((wordBytes words).data.toList.map UInt8.toBitVec) = words := by
  simp only [wordBytes, List.toList_toArray, List.map_map,
    show UInt8.toBitVec ∘ UInt8.ofBitVec = id by rfl, List.map_id]
  induction words with
  | nil => rfl
  | cons w ws ih =>
    rw [List.length_cons, decode, LinearMemory.encode,
        List.take_left' (Endian.disassembleLE_length _ 8),
        List.drop_left' (Endian.disassembleLE_length _ 8), Endian.assemble_disassemble,
        Nat.mod_eq_of_lt w.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq, ih]

/-- First translate all handles, then check integrity in vector or map order. -/
def load (mem : ByteArray) (table : GuestAbi.Frame) (pos count : UInt32) :
    Result (List Word) := do
  extent pos (count.toNat * 8)
  let bytes ← Guest.read mem pos.toNat (count.toNat * 8)
  (decode count.toNat (bytes.data.toList.map UInt8.toBitVec)).mapM (GuestAbi.translate table)

def vecNew (frame : Frame) (table : GuestAbi.Frame) (pos count : UInt32) :
    Result (List Word) := do
  let mem ← access frame (extent pos (count.toNat * 8))
  let values ← load mem table pos count
  let _ ← values.mapM (GuestAbi.check table)
  return values

private def readNames (mem : ByteArray) (pos : Nat) : Nat → Result (List ByteArray)
  | 0 => .ok []
  | n + 1 => do
    let name ← Guest.readSlice mem pos >>= SymbolCodec.validateObject
    return name :: (← readNames mem (pos + 8) n)

private def checkOrder (prev : Option ByteArray) (key : ByteArray) : Result Unit :=
  match prev with
  | some p => if compare p key = .lt then .ok () else .error (.hostError 4 2)
  | none => .ok ()

/-- Sparse creation compares each key before checking its value, including
keys for values filtered out as Void. Dense creation checks order last. -/
private def sparseFields (table : GuestAbi.Frame) (prev : Option ByteArray) :
    Fields → Result Fields
  | [] => .ok []
  | (key, value) :: entries => do
    checkOrder prev key
    let _ ← GuestAbi.check table value
    let rest ← sparseFields table (some key) entries
    return if value = Value.fromVoid then rest else (key, value) :: rest

def mapNew (sparse : Bool) (frame : Frame) (table : GuestAbi.Frame)
    (keys vals count : UInt32) : Result Fields := do
  let mem ← access frame
  let names ← readNames mem keys.toNat count.toNat
  let values ← load mem table vals count
  if sparse then sparseFields table none (names.zip values)
  else
    let _ ← values.mapM (GuestAbi.check table)
    if Guest.ascending names then return names.zip values
    else throw (.hostError 4 2)

/-- The map's keys are admitted symbols in strict ascending order. Scan and
check each query before the next descriptor. Snapshot all results before
writing, including when output aliases the key slice descriptors. -/
private def query (sparse : Bool) (mem : ByteArray) (entries : Fields) (pos : Nat)
    (prev : Option ByteArray) : Nat → Result (List Word)
  | 0 => .ok []
  | n + 1 => do
    let key ← Guest.readSlice mem pos
    checkOrder prev key
    if sparse then
      let value := (entries.lookup key).getD Value.fromVoid
      return value :: (← query sparse mem entries (pos + 8) (some key) n)
    else
      let (name, value) :: rest := entries | throw (.hostError 4 2)
      if name ≠ key then throw (.hostError 4 2)
      return value :: (← query sparse mem rest (pos + 8) (some key) n)

def mapUnpack (sparse : Bool) (frame : Frame) (table : GuestAbi.Frame)
    (entries : Fields) (keys vals count : UInt32) : Effect GuestAbi.Frame :=
  let prepared : Result (ByteArray × List Word) := do
    let mem ← access frame
    if !sparse && entries.length != count.toNat then throw (.hostError 4 9)
    return (mem, ← query sparse mem entries keys.toNat none count.toNat)
  match prepared with
  | .error e => ⟨frame, table, .error e⟩
  | .ok (mem, values) => write GuestAbi.exportVal table mem vals values

abbrev denseNew := mapNew false
abbrev sparseNew := mapNew true
abbrev denseUnpack := mapUnpack false
abbrev sparseUnpack := mapUnpack true

theorem pack_translate (table : GuestAbi.Frame) (values : List Word)
    (ok : (pack GuestAbi.exportVal table values).result = .ok ()) :
    let p := pack GuestAbi.exportVal table values
    GuestAbi.Extends table p.table ∧ p.table.objects = table.objects ∧
      p.words.mapM (GuestAbi.translate p.table) = .ok values := by
  induction values generalizing table with
  | nil => exact ⟨.refl _, rfl, rfl⟩
  | cons w ws ih =>
    simp only [pack] at *
    split at ok
    · contradiction
    next rel nextTable step =>
      obtain ⟨extendsTail, objTail, trTail⟩ := ih nextTable ok
      obtain ⟨trHead, objHead, _⟩ := GuestAbi.export_translate step
      have preserved := extendsTail.translate trHead
      refine ⟨(GuestAbi.export_extends step).trans extendsTail, objTail.trans objHead, ?_⟩
      rw [List.mapM_cons, preserved]
      simp only [Bind.bind, Except.bind, trTail]
      rfl

theorem read_after_replace (mem slice : ByteArray) (pos : Nat) :
    Guest.read (Bytes.replace mem pos slice) pos slice.size = .ok slice := by
  unfold Guest.read
  rw [Bytes.replace_size, ite_eq_left (Nat.le_max_right _ _)]
  apply congrArg Except.ok
  apply ByteArray.ext
  rw [ByteArray.data_extract]
  apply Array.ext_getElem?
  intro i
  rw [Array.getElem?_extract, ByteArray.size_data, Bytes.replace_size,
      Nat.min_eq_left (Nat.le_max_right _ _), Nat.add_sub_cancel_left]
  split
  · exact Bytes.replace_slice_byte _ _ (by assumption)
  · symm; exact Array.getElem?_eq_none (by simpa using Nat.le_of_not_gt (by assumption : ¬ i < slice.size))

/-- All successful byte, string and symbol writes read back the requested
slice exactly, including zero-length writes and nonzero source offsets. -/
theorem copyTo_roundtrip {mem obj out : ByteArray} {src dst len : UInt32}
    (ok : copyTo (.active mem) obj src dst len = (.active out, .ok ())) :
    out.size = mem.size ∧
    bytesNew (.active out) dst len = .ok (obj.extract src.toNat (src.toNat + len.toNat)) := by
  by_cases overflow : src.toNat + len.toNat ≥ 2^32
  · simp [copyTo, access, extent, overflow, Bind.bind, Except.bind] at ok
  by_cases over : src.toNat + len.toNat > obj.size
  · simp [copyTo, access, extent, overflow, over, Bind.bind, Except.bind] at ok
  by_cases bad : dst.toNat + len.toNat > mem.size
  · simp [copyTo, access, extent, overflow, over, Bind.bind, Except.bind, Guest.copyTo, bad] at ok
  simp [copyTo, access, extent, overflow, over, Bind.bind, Except.bind, Guest.copyTo, bad] at ok
  subst out
  have size : (obj.extract src.toNat (src.toNat + len.toNat)).size = len.toNat := by
    rw [ByteArray.size_extract]
    omega
  constructor
  · rw [Bytes.replace_size, size]
    omega
  · have read := read_after_replace mem (obj.extract src.toNat (src.toNat + len.toNat)) dst.toNat
    rw [size] at read
    exact read

/-- For admitted absolute words, any successful unpack can be read back
at the same address. Repeated objects can acquire different guest handles
while retaining their exact absolute identities. -/
theorem vec_roundtrip {mem : ByteArray} {table : GuestAbi.Frame} {values : List Word}
    {pos count : UInt32} {decoded : List RuntimeVal}
    (valid : values.mapM (GuestAbi.check table) = .ok decoded)
    (ok : (vecUnpack (.active mem) table values pos count).result = .ok ()) :
    let w := vecUnpack (.active mem) table values pos count
    vecNew w.frame w.table pos count = .ok values := by
  simp only [vecUnpack, vecUnpackWith, access, extent, Bind.bind, Except.bind] at ok ⊢
  by_cases len : values.length = count.toNat
  case neg => simp [len] at ok
  by_cases fits : pos.toNat + count.toNat * 8 ≥ 2^32
  · simp [len, fits] at ok
  by_cases bounds : pos.toNat + count.toNat * 8 > mem.size
  · simp [len, fits, write, bounds] at ok
  simp only [len, ne_eq, not_true_eq_false, fits, bounds, write, ↓reduceIte] at ok ⊢
  let p := pack GuestAbi.exportVal table values
  have plen : p.words.length = count.toNat :=
    ((pack_count GuestAbi.exportVal table values).2.mp ok).trans len
  obtain ⟨_, objects, tr⟩ := pack_translate table values ok
  have checked : values.mapM (GuestAbi.check p.table) = .ok decoded := by
    have same : GuestAbi.check p.table = GuestAbi.check table := by
      funext a
      simp only [GuestAbi.check, show p.table.objects = table.objects from objects]
    rw [same, valid]
  have read := read_after_replace mem (wordBytes p.words) pos.toNat
  rw [wordBytes_size, plen] at read
  have dec := decode_bytes p.words
  rw [plen] at dec
  simp only [vecNew, access, extent, fits, ↓reduceIte, Bind.bind, Except.bind, load,
    read, dec, tr, checked, p]
  rfl

end SorobanLean.Host.MemoryAbi
#assert_module_standard_axioms
