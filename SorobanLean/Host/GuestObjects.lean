import SorobanLean.Host.GuestU64
import SorobanLean.Host.MapModel
import SorobanLean.Host.ScalarCodec

namespace SorobanLean.Host.GuestObjects

open SorobanLean.Wasm

abbrev Word := BitVec 64
abbrev Account := BitVec 256

inductive Scalar where
  | u64 (value : Word)
  | address (account : Account)
  deriving DecidableEq, Repr

abbrev IntSign := SorobanLean.Host.IntSign

local instance : Repr ByteArray where
  reprPrec bytes prec := reprPrec bytes.data prec

/-- Preserve the wire representation of a value received from this guest frame.
    A decoded value supplied by the caller has no existing guest reference. -/
structure VectorEntry where
  value : RuntimeVal
  source : Option Word := none
  deriving DecidableEq, Repr

inductive Object where
  | scalar (value : Scalar)
  | vector (values : List VectorEntry)
  | map (entries : List (VectorEntry × VectorEntry))
  | i64 (bits : Word)
  | int128 (sign : IntSign) (bits : BitVec 128)
  | int256 (sign : IntSign) (bits : BitVec 256)
  | timepoint (value : ScalarCodec.TimepointObject)
  | duration (value : ScalarCodec.DurationObject)
  | bytes (value : ByteArray)
  | string (value : ByteArray)
  | symbol (value : ByteArray)
  | contractAddress (contractId : Account)
  | muxedAccount (key : BitVec 256) (id : BitVec 64)
  | muxedContract (hash : BitVec 256) (id : BitVec 64)
  | executableTag (bytes : ByteArray)
  deriving DecidableEq, Repr

abbrev Table := Array Object

def Object.tag : Object → Value.Tag
  | .scalar (.u64 _) => 64
  | .scalar (.address _) => 77
  | .vector _ => 75
  | .map _ => 76
  | .i64 _ => 65
  | .int128 sign _ => ScalarCodec.int128ObjectTag sign
  | .int256 .unsigned _ => 70
  | .int256 .signed _ => 71
  | .timepoint _ => ScalarCodec.timepointObjectTag
  | .duration _ => ScalarCodec.durationObjectTag
  | .bytes _ => 72
  | .string _ => 73
  | .symbol _ => 74
  | .contractAddress _ => 77
  | .muxedAccount .. | .muxedContract .. => 78
  | .executableTag _ => 79

def invalidValue : Trap := .hostError 8 2

def unexpectedType : Trap := .hostError 8 8

def mapError : MapModel.Error Trap → Trap
  | .comparison trap => trap
  | .missingValue => .hostError 4 3
  | .indexBounds => .hostError 4 1
  | .invalidInput => .hostError 4 2
  | .internalError => .hostError 4 7
  | .arithDomain => .hostError 8 0

def reference (index : Nat) (tag : Value.Tag) : Word :=
  Value.packFields (BitVec.ofNat 32 (2 * index)) 0 tag

/-- The native VM translates object handles before checking integrity and clears
the reserved bits when constructing the translated word. -/
def canonicalObjectWord (wire : Word) : Word :=
  Value.packFields (Value.major wire) 0 (Value.rawTag wire)

@[simp] theorem canonicalObjectWord_reference (index : Nat) (tag : Value.Tag) :
    canonicalObjectWord (reference index tag) = reference index tag := by
  simp [canonicalObjectWord, reference]

@[simp] theorem rawTag_reference (index : Nat) (tag : Value.Tag) :
    Value.rawTag (reference index tag) = tag := by
  simp [reference]

/-- All object kinds share one invocation-local table of relative handles. -/
def lookup (table : Table) (wire : Word) : Except Trap Object := do
  let handle := (Value.major wire).toNat
  if Value.minor wire != 0 || handle % 2 != 0 then throw invalidValue
  let some object := table[handle / 2]? | throw invalidValue
  if Value.rawTag wire != object.tag then throw invalidValue
  return object

def alloc (table : Table) (object : Object) : Except Trap (Word × Table) :=
  if table.size < 2^31 then .ok (reference table.size object.tag, table.push object)
  else .error .resourceLimit

/-- Successful allocation appends the supplied object to the table. -/
theorem allocated_table (table after : Table) (object : Object) (wire : Word)
    (encoded : alloc table object = .ok (wire, after)) :
    after = table ∨ ∃ appended, after = table.push appended := by
  unfold alloc at encoded
  split at encoded
  · exact Or.inr ⟨object, (Prod.mk.inj (Except.ok.inj encoded)).2.symm⟩
  · contradiction

def encode (table : Table) (value : Scalar) : Except Trap (Word × Table) :=
  match value with
  | .u64 v =>
    if v.toNat < GuestU64.smallMaxExclusive then .ok (GuestU64.encodeInline v, table)
    else alloc table (.scalar value)
  | .address _ => alloc table (.scalar value)

def decode (table : Table) (wire : Word) : Except Trap Scalar := do
  if wire.toNat % 256 = 6 then
    return .u64 (BitVec.ofNat 64 (wire.toNat / 256))
  let .scalar value ← lookup table wire | throw invalidValue
  return value

def readU64 (table : Table) (wire : Word) : Except Trap Word := do
  let .scalar (.u64 value) ← lookup table wire | throw invalidValue
  return value

def readAccount (table : Table) (wire : Word) : Except Trap Account := do
  let .scalar (.address account) ← lookup table wire | throw invalidValue
  return account

def readAddress (table : Table) (wire : Word) : Except Trap RuntimeVal := do
  match ← lookup table wire with
  | .scalar (.address account) => return .address account
  | .contractAddress contractId => return .contractAddress contractId
  | _ => throw invalidValue

def readMuxedAddress (table : Table) (wire : Word) : Except Trap RuntimeVal := do
  match ← lookup table wire with
  | .muxedAccount key id => return .muxedAccount key id
  | .muxedContract hash id => return .muxedContract hash id
  | _ => throw invalidValue

def vectorEntries (table : Table) (wire : Word) : Except Trap (List VectorEntry) := do
  let .vector entries ← lookup table wire | throw invalidValue
  return entries

def readVector (table : Table) (wire : Word) : Except Trap (List RuntimeVal) :=
  (vectorEntries table wire).map (List.map VectorEntry.value)

def mapEntries (table : Table) (wire : Word) : Except Trap (List (VectorEntry × VectorEntry)) := do
  let .map entries ← lookup table wire | throw invalidValue
  return entries

def readMap (table : Table) (wire : Word) : Except Trap (List (RuntimeVal × RuntimeVal)) :=
  (mapEntries table wire).map (List.map fun (key, value) => (key.value, value.value))

def readSymbolObject (table : Table) (wire : Word) : Except Trap ByteArray := do
  let .symbol bytes ← lookup table wire | throw invalidValue
  return bytes

def readBytes (table : Table) (wire : Word) : Except Trap ByteArray := do
  if Value.rawTag wire != 72 then throw unexpectedType
  let .bytes bytes ← lookup table wire | throw unexpectedType
  return bytes

/-- Marshalling a typed BytesObject argument checks the translated handle before
entering the Rust host method. -/
def readBytesArgument (table : Table) (wire : Word) : Except Trap ByteArray :=
  (readBytes table (canonicalObjectWord wire)).mapError fun _ => invalidValue

def readString (table : Table) (wire : Word) : Except Trap ByteArray := do
  if Value.rawTag wire != 73 then throw unexpectedType
  let .string bytes ← lookup table wire | throw unexpectedType
  return bytes

def readExecutableTag (table : Table) (wire : Word) : Except Trap ByteArray := do
  if Value.rawTag wire != 79 then throw unexpectedType
  let .executableTag bytes ← lookup table wire | throw unexpectedType
  return bytes

def readU32 (wire : Word) : Except Trap (BitVec 32) := do
  let some bits := Value.tryU32 wire | throw unexpectedType
  if Value.minor wire != 0 then throw invalidValue
  return bits

theorem lookup_reference (table : Table) (i : Nat) (tag : Value.Tag) (fits : i < 2^31) :
    lookup table (reference i tag) =
      match table[i]? with
      | none => .error invalidValue
      | some object => if tag = object.tag then .ok object else .error invalidValue := by
  have handle : (BitVec.ofNat 32 (2 * i)).toNat = 2 * i := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 2*i < 2^32)]
  have even : (2 * i) % 2 = 0 := by omega
  have half : (2 * i) / 2 = i := by omega
  cases found : table[i]? <;>
    simp [lookup, reference, handle, even, half, found, Bind.bind, Except.bind, Pure.pure] <;> rfl

theorem alloc_lookup (table : Table) (object : Object) (capacity : table.size < 2^31) :
    lookup (table.push object) (reference table.size object.tag) = .ok object := by
  rw [lookup_reference _ _ _ capacity]
  simp

theorem contract_address_is_not_account (table : Table) (id : Account)
    (capacity : table.size < 2^31) :
    readAccount (table.push (.contractAddress id)) (reference table.size 77) =
      .error invalidValue := by
  have found := alloc_lookup table (.contractAddress id) capacity
  simp [readAccount, Object.tag] at found ⊢
  simp [found, Bind.bind, Except.bind]
  rfl

theorem read_contract_address (table : Table) (id : Account) (capacity : table.size < 2^31) :
    readAddress (table.push (.contractAddress id)) (reference table.size 77) =
      .ok (.contractAddress id) := by
  have found := alloc_lookup table (.contractAddress id) capacity
  simp [readAddress, Object.tag] at found ⊢
  simp [found, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem wrong_reference_tag (table : Table) (index : Nat) (object : Object) (tag : Value.Tag)
    (capacity : index < 2^31) (found : table[index]? = some object) (mismatch : tag ≠ object.tag) :
    lookup table (reference index tag) = .error invalidValue := by
  simp [lookup_reference _ _ _ capacity, found, mismatch]

end SorobanLean.Host.GuestObjects
