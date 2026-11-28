import SorobanLean.Host.GuestObjects
import SorobanLean.Host.Int256Codec

namespace SorobanLean.Host.GuestInt256

open SorobanLean.Wasm
open GuestObjects (IntSign Object Table)

abbrev Word := BitVec 64

abbrev Val := RuntimeVal

private def unexpectedType : Trap := .hostError 8 8

def intSmallTag : IntSign → Value.Tag
  | .unsigned => 12
  | .signed => 13

def extendSmall (sign : IntSign) (width : Nat) (body : Value.Body) : BitVec width :=
  match sign with
  | .unsigned => body.setWidth width
  | .signed => body.signExtend width

private def encodeNumeric (table : Table) (sign : IntSign) (bits : BitVec width)
    (tag : Value.Tag) (object : Object) : Except Trap (Word × Table) :=
  let body := bits.setWidth 56
  if extendSmall sign width body = bits then .ok (Value.pack body tag, table)
  else GuestObjects.alloc table object

def encodeInt256 (table : Table) (sign : IntSign) (bits : Math.Word) :
    Except Trap (Word × Table) :=
  encodeNumeric table sign bits (intSmallTag sign) (.int256 sign bits)

def encodeI64 (table : Table) (bits : Word) : Except Trap (Word × Table) :=
  encodeNumeric table .signed bits 7 (.i64 bits)

def readInt256Object (table : Table) (sign : IntSign) (wire : Word) : Except Trap Math.Word := do
  if Value.rawTag wire != (Object.int256 sign 0).tag then throw unexpectedType
  let .int256 actual bits ← GuestObjects.lookup table wire | throw unexpectedType
  if actual != sign then throw unexpectedType
  return bits

def readInt256 (table : Table) (sign : IntSign) (wire : Word) : Except Trap Math.Word :=
  if Value.rawTag wire = intSmallTag sign then
    .ok (extendSmall sign 256 (Value.body wire))
  else readInt256Object table sign wire

def readI64Object (table : Table) (wire : Word) : Except Trap Word := do
  if Value.rawTag wire != 65 then throw unexpectedType
  let .i64 bits ← GuestObjects.lookup table wire | throw unexpectedType
  return bits

private def readU64Object (table : Table) (wire : Word) : Except Trap Word :=
  if Value.rawTag wire = 64 then GuestObjects.readU64 table wire
  else .error unexpectedType

def readBytes (table : Table) (wire : Word) : Except Trap ByteArray := do
  if Value.rawTag wire != 72 then throw unexpectedType
  let .bytes bytes ← GuestObjects.lookup table wire | throw unexpectedType
  return bytes

def readU32 (wire : Word) : Except Trap (BitVec 32) := do
  let some bits := Value.tryU32 wire | throw unexpectedType
  if Value.minor wire != 0 then throw GuestObjects.invalidValue
  return bits

def encode (table : Table) : Val → Except Trap (Word × Table)
  | .void => .ok (Value.fromVoid, table)
  | .bool value => .ok (Value.fromBool value, table)
  | .u32 bits => .ok (Value.fromU32 bits, table)
  | .u64 bits => GuestObjects.encode table (.u64 bits)
  | .i64 bits => encodeI64 table bits
  | .int256 sign bits => encodeInt256 table sign bits
  | .bytes bytes => GuestObjects.alloc table (.bytes bytes)
  | .address account => GuestObjects.encode table (.address account)

def readStorageKey (table : Table) (wire : Word) : Except Trap Word := do
  let .u64 key ← GuestObjects.decode table wire | throw unexpectedType
  return key

def decode (table : Table) (wire : Word) : Except Trap Val :=
  match (Value.rawTag wire).toNat with
  | 0 | 1 =>
    let value := Value.rawTag wire = 1
    if wire = Value.fromBool (decide value) then .ok (.bool (decide value))
    else .error GuestObjects.invalidValue
  | 2 => if wire = Value.fromVoid then .ok .void else .error GuestObjects.invalidValue
  | 4 => (readU32 wire).map .u32
  | 6 => .ok (.u64 (extendSmall .unsigned 64 (Value.body wire)))
  | 7 => .ok (.i64 (extendSmall .signed 64 (Value.body wire)))
  | 12 | 70 => (readInt256 table .unsigned wire).map (.int256 .unsigned)
  | 13 | 71 => (readInt256 table .signed wire).map (.int256 .signed)
  | 64 => (readU64Object table wire).map .u64
  | 65 => (readI64Object table wire).map .i64
  | 72 => (readBytes table wire).map .bytes
  | 77 => (GuestObjects.readAccount table wire).map .address
  | _ => .error unexpectedType

theorem read_uint_small (body : Value.Body) (width : Nat) (fits : 56 ≤ width) :
    (extendSmall .unsigned width body).toNat = body.toNat :=
  BitVec.toNat_setWidth_of_le fits

theorem read_int_small (body : Value.Body) (width : Nat) (fits : 56 ≤ width) :
    (extendSmall .signed width body).toInt = body.toInt :=
  BitVec.toInt_signExtend_of_le fits

theorem unsigned_fits_small {width : Nat} (bits : BitVec width) (widthBound : 56 ≤ width) :
    extendSmall .unsigned width (bits.setWidth 56) = bits ↔ bits.toNat < 2^56 := by
  rw [← BitVec.toNat_inj, read_uint_small _ _ widthBound, BitVec.toNat_setWidth]
  constructor
  · intro eq
    exact eq ▸ Nat.mod_lt _ (by decide)
  · exact Nat.mod_eq_of_lt

theorem signed_fits_small {width : Nat} (bits : BitVec width) (widthBound : 56 ≤ width) :
    extendSmall .signed width (bits.setWidth 56) = bits ↔
      -(2^55 : Int) ≤ bits.toInt ∧ bits.toInt < 2^55 := by
  rw [← BitVec.toInt_inj, read_int_small _ _ widthBound, ← BitVec.signExtend_eq_setWidth_of_le bits widthBound,
    BitVec.toInt_signExtend_eq_toInt_bmod_of_le bits widthBound]
  constructor
  · intro eq
    have lower : -(2^55 : Int) ≤ Int.bmod bits.toInt (2^56) :=
      Int.le_bmod (by decide : 0 < (2^56 : Nat))
    have upper : Int.bmod bits.toInt (2^56) < (2^55 : Int) :=
      Int.bmod_lt (by decide : 0 < (2^56 : Nat))
    exact eq ▸ ⟨lower, upper⟩
  · rintro ⟨lower, upper⟩
    exact Int.bmod_eq_of_le lower upper

theorem encode_uint256_spec (table : Table) (bits : Math.Word) :
    encodeInt256 table .unsigned bits =
      if bits.toNat < 2^56 then .ok (Value.pack (bits.setWidth 56) 12, table)
      else GuestObjects.alloc table (.int256 .unsigned bits) := by
  simp only [encodeInt256, encodeNumeric, unsigned_fits_small bits (by decide), intSmallTag]

theorem encode_int256_spec (table : Table) (bits : Math.Word) :
    encodeInt256 table .signed bits =
      if -(2^55 : Int) ≤ bits.toInt ∧ bits.toInt < 2^55 then
        .ok (Value.pack (bits.setWidth 56) 13, table)
      else GuestObjects.alloc table (.int256 .signed bits) := by
  simp only [encodeInt256, encodeNumeric, signed_fits_small bits (by decide), intSmallTag]

theorem read_int256_allocated (table : Table) (sign : IntSign) (bits : Math.Word)
    (capacity : table.size < 2^31) :
    let object := Object.int256 sign bits
    readInt256Object (table.push object) sign (GuestObjects.reference table.size object.tag) =
      .ok bits := by
  have found := GuestObjects.alloc_lookup table (.int256 sign bits) capacity
  cases sign <;> simp [Object.tag] at found <;>
    simp [readInt256Object, found, Object.tag, Bind.bind, Except.bind, Pure.pure] <;> rfl

theorem read_int256_encoded {table next : Table} {sign : IntSign} {bits : Math.Word} {wire : Word}
    (success : encodeInt256 table sign bits = .ok (wire, next)) :
    readInt256 next sign wire = .ok bits := by
  simp only [encodeInt256, encodeNumeric] at success
  split at success
  · next fits =>
    cases success
    simp [readInt256, fits]
  · unfold GuestObjects.alloc at success
    split at success
    · next capacity =>
      cases success
      have readObject := read_int256_allocated table sign bits capacity
      cases sign <;>
        simpa [readInt256, intSmallTag, GuestObjects.Object.tag]
          using readObject
    · contradiction

private def fromPieces : IntSign → Word → Word → Word → Word → Math.Word
  | .unsigned, hh, hl, lh, ll =>
    Int256Codec.obj_from_u256_pieces (.ofBitVec hh) (.ofBitVec hl) (.ofBitVec lh) (.ofBitVec ll)
  | .signed, hh, hl, lh, ll =>
    Int256Codec.obj_from_i256_pieces (.ofBitVec hh) (.ofBitVec hl) (.ofBitVec lh) (.ofBitVec ll)

private def fromBytes (sign : IntSign) (bytes : ByteArray) : Except Trap Math.Word :=
  (match sign with
   | .unsigned => Int256Codec.u256_val_from_be_bytes bytes
   | .signed => Int256Codec.i256_val_from_be_bytes bytes).mapError fun _ => .hostError 4 9

private def toBytes (sign : IntSign) (bits : Math.Word) : ByteArray :=
  match sign with
  | .unsigned => Int256Codec.u256_val_to_be_bytes bits
  | .signed => Int256Codec.i256_val_to_be_bytes bits

abbrev ArithmeticResult := Except Math.ArithmeticError (Option Math.Word)

private def trapping {α : Type} (op : Math.Word → α → Except Math.ArithmeticError Math.Word)
    (lhs : Math.Word) (rhs : α) : ArithmeticResult :=
  (op lhs rhs).map some

private def nullable {α : Type} (op : Math.Word → α → Option Math.Word)
    (lhs : Math.Word) (rhs : α) : ArithmeticResult :=
  .ok (op lhs rhs)

private inductive Operation where
  | makeU64
  | readU64
  | makeI64
  | readI64
  | fromParts (sign : IntSign)
  | part (sign : IntSign) (get : Math.Word → Word)
  | fromBE (sign : IntSign)
  | toBE (sign : IntSign)
  | binary (sign : IntSign) (op : Math.Word → Math.Word → ArithmeticResult)
  | counted (sign : IntSign) (op : Math.Word → Math.U32 → ArithmeticResult)
  | byteAt
  | bytesLen

private def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "i", "_" => some .makeU64
  | "i", "0" => some .readU64
  | "i", "1" => some .makeI64
  | "i", "2" => some .readI64
  | "i", "9" => some (.fromParts .unsigned)
  | "i", "a" => some (.fromBE .unsigned)
  | "i", "b" => some (.toBE .unsigned)
  | "i", "c" => some (.part .unsigned (UInt64.toBitVec ∘ Int256Codec.obj_to_u256_hi_hi))
  | "i", "d" => some (.part .unsigned (UInt64.toBitVec ∘ Int256Codec.obj_to_u256_hi_lo))
  | "i", "e" => some (.part .unsigned (UInt64.toBitVec ∘ Int256Codec.obj_to_u256_lo_hi))
  | "i", "f" => some (.part .unsigned (UInt64.toBitVec ∘ Int256Codec.obj_to_u256_lo_lo))
  | "i", "g" => some (.fromParts .signed)
  | "i", "h" => some (.fromBE .signed)
  | "i", "i" => some (.toBE .signed)
  | "i", "j" => some (.part .signed (Int64.toBitVec ∘ Int256Codec.obj_to_i256_hi_hi))
  | "i", "k" => some (.part .signed (UInt64.toBitVec ∘ Int256Codec.obj_to_i256_hi_lo))
  | "i", "l" => some (.part .signed (UInt64.toBitVec ∘ Int256Codec.obj_to_i256_lo_hi))
  | "i", "m" => some (.part .signed (UInt64.toBitVec ∘ Int256Codec.obj_to_i256_lo_lo))
  | "i", "n" => some (.binary .unsigned (trapping Math.u256_add))
  | "i", "o" => some (.binary .unsigned (trapping Math.u256_sub))
  | "i", "p" => some (.binary .unsigned (trapping Math.u256_mul))
  | "i", "q" => some (.binary .unsigned (trapping Math.u256_div))
  | "i", "r" => some (.binary .unsigned (trapping Math.u256_rem_euclid))
  | "i", "s" => some (.counted .unsigned (trapping Math.u256_pow))
  | "i", "t" => some (.counted .unsigned (trapping Math.u256_shl))
  | "i", "u" => some (.counted .unsigned (trapping Math.u256_shr))
  | "i", "v" => some (.binary .signed (trapping Math.i256_add))
  | "i", "w" => some (.binary .signed (trapping Math.i256_sub))
  | "i", "x" => some (.binary .signed (trapping Math.i256_mul))
  | "i", "y" => some (.binary .signed (trapping Math.i256_div))
  | "i", "z" => some (.binary .signed (trapping Math.i256_rem_euclid))
  | "i", "A" => some (.counted .signed (trapping Math.i256_pow))
  | "i", "B" => some (.counted .signed (trapping Math.i256_shl))
  | "i", "C" => some (.counted .signed (trapping Math.i256_shr))
  | "i", "H" => some (.binary .unsigned (nullable Math.u256_checked_add))
  | "i", "I" => some (.binary .unsigned (nullable Math.u256_checked_sub))
  | "i", "J" => some (.binary .unsigned (nullable Math.u256_checked_mul))
  | "i", "K" => some (.counted .unsigned (nullable Math.u256_checked_pow))
  | "i", "L" => some (.binary .signed (nullable Math.i256_checked_add))
  | "i", "M" => some (.binary .signed (nullable Math.i256_checked_sub))
  | "i", "N" => some (.binary .signed (nullable Math.i256_checked_mul))
  | "i", "O" => some (.counted .signed (nullable Math.i256_checked_pow))
  | "b", "6" => some .byteAt
  | "b", "8" => some .bytesLen
  | _, _ => none

private def Operation.arity : Operation → Nat
  | .fromParts _ => 4
  | .binary _ _ | .counted _ _ | .byteAt => 2
  | _ => 1

def supports (imported : Import) : Bool := (operation imported).isSome

def link (wasm : Module) : Except Trap Unit := do
  for imported in wasm.imports do
    let some op := operation imported | throw .unsupportedImport
    let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
    if signature.params != Array.replicate op.arity .i64 || signature.result != some .i64 then
      throw .typeMismatch

def arithmeticReply (table : Table) (sign : IntSign) : ArithmeticResult →
    Except Trap (Word × Table)
  | .error .arithDomain => .error (.hostError 4 0)
  | .ok none => .ok (Value.fromVoid, table)
  | .ok (some bits) => encodeInt256 table sign bits

private def execute (table : Table) : Operation → List Wasm.Value → Except Trap (Word × Table)
  | .makeU64, [.i64 bits] => GuestObjects.alloc table (.scalar (.u64 bits))
  | .readU64, [.i64 token] => (readU64Object table token).map (·, table)
  | .makeI64, [.i64 bits] => GuestObjects.alloc table (.i64 bits)
  | .readI64, [.i64 token] => (readI64Object table token).map (·, table)
  | .fromParts sign, [.i64 hh, .i64 hl, .i64 lh, .i64 ll] =>
    GuestObjects.alloc table (.int256 sign (fromPieces sign hh hl lh ll))
  | .part sign get, [.i64 token] =>
    (readInt256Object table sign token).map fun bits => (get bits, table)
  | .fromBE sign, [.i64 token] => do
    let bits ← fromBytes sign (← readBytes table token)
    encodeInt256 table sign bits
  | .toBE sign, [.i64 token] => do
    let bits ← readInt256 table sign token
    GuestObjects.alloc table (.bytes (toBytes sign bits))
  | .binary sign op, [.i64 lhs, .i64 rhs] => do
    let x ← readInt256 table sign lhs
    let y ← readInt256 table sign rhs
    arithmeticReply table sign (op x y)
  | .counted sign op, [.i64 lhs, .i64 rhs] => do
    let x ← readInt256 table sign lhs
    let n ← readU32 rhs
    arithmeticReply table sign (op x n)
  | .byteAt, [.i64 token, .i64 index] => do
    let bytes ← readBytes table token
    let i ← readU32 index
    let some byte := bytes.data[i.toNat]? | throw (.hostError 4 1)
    return (Value.fromU32 (BitVec.ofNat 32 byte.toNat), table)
  | .bytesLen, [.i64 token] => do
    let bytes ← readBytes table token
    return (Value.fromU32 (BitVec.ofNat 32 bytes.size), table)
  | _, _ => .error .typeMismatch

private def reply (table : Table) (memory : Option MemoryState) :
    Except Trap (Word × Table) → VM.HostReply Table
  | .error error => { result := .error error, memory, state := table }
  | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }

def invoke : VM.Host Table := fun imported args memory table =>
  reply table memory <|
    match operation imported with
    | none => .error .unsupportedImport
    | some op => execute table op args.toList

def runExport (wasm : Module) (name : String) (args : List Val) (fuel : Nat := 10000) :
    Except Trap Val := do
  link wasm
  let mut table := #[]
  let mut argv := #[]
  for arg in args do
    let (wire, next) ← encode table arg
    table := next
    argv := argv.push (.i64 wire)
  let (result, next) ← VM.runExport wasm invoke table name argv fuel
  let some (.i64 wire) := result | throw .typeMismatch
  decode next wire

theorem arithmetic_trap_result (table : Table) (sign : IntSign) :
    arithmeticReply table sign (.error .arithDomain) = .error (.hostError 4 0) := rfl

theorem arithmetic_void_result (table : Table) (sign : IntSign) :
    arithmeticReply table sign (.ok none) = .ok (Value.fromVoid, table) := rfl

theorem arithmetic_value_result {table next : Table} {sign : IntSign} {bits : Math.Word}
    {wire : Word} (success : arithmeticReply table sign (.ok (some bits)) = .ok (wire, next)) :
    readInt256 next sign wire = .ok bits :=
  read_int256_encoded success

theorem obj_from_i64_wire (table : Table) (memory : Option MemoryState)
    (bits : Word) (capacity : table.size < 2^31) :
    invoke ⟨"i", "1", 0⟩ #[.i64 bits] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 65)))
        memory
        state := table.push (.i64 bits) } := by
  simp [invoke, operation, execute, reply, GuestObjects.alloc, Object.tag, capacity]

theorem obj_to_i64_wire (table : Table) (memory : Option MemoryState)
    (index : Nat) (bits : Word) (capacity : index < 2^31) (found : table[index]? = some (.i64 bits)) :
    invoke ⟨"i", "2", 0⟩ #[.i64 (GuestObjects.reference index 65)] memory table =
      { result := .ok (some (.i64 bits)), memory, state := table } := by
  simp [invoke, operation, execute, reply, readI64Object, GuestObjects.lookup_reference _ _ _ capacity,
    Object.tag, found, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map]

theorem invoke_from_parts (table : Table) (memory : Option MemoryState)
    (imported : Import) (sign : IntSign) (hh hl lh ll : Word)
    (dispatch : operation imported = some (.fromParts sign)) :
    invoke imported #[.i64 hh, .i64 hl, .i64 lh, .i64 ll] memory table =
      reply table memory (GuestObjects.alloc table (.int256 sign (fromPieces sign hh hl lh ll))) := by
  simp [invoke, dispatch, execute]

theorem invoke_part (table : Table) (memory : Option MemoryState)
    (imported : Import) (sign : IntSign) (get : Math.Word → Word) (token : Word)
    (dispatch : operation imported = some (.part sign get)) :
    invoke imported #[.i64 token] memory table =
      reply table memory ((readInt256Object table sign token).map fun bits => (get bits, table)) := by
  simp [invoke, dispatch, execute]

theorem invoke_from_be (table : Table) (memory : Option MemoryState)
    (imported : Import) (sign : IntSign) (token : Word) (bytes : ByteArray)
    (dispatch : operation imported = some (.fromBE sign))
    (input : readBytes table token = .ok bytes) :
    invoke imported #[.i64 token] memory table =
      reply table memory (fromBytes sign bytes >>= encodeInt256 table sign) := by
  simp [invoke, dispatch, execute, input, Bind.bind, Except.bind]

theorem invoke_to_be (table : Table) (memory : Option MemoryState)
    (imported : Import) (sign : IntSign) (token : Word) (bits : Math.Word)
    (dispatch : operation imported = some (.toBE sign))
    (input : readInt256 table sign token = .ok bits) :
    invoke imported #[.i64 token] memory table =
      reply table memory (GuestObjects.alloc table (.bytes (toBytes sign bits))) := by
  simp [invoke, dispatch, execute, input, Bind.bind, Except.bind]

theorem invoke_binary (table : Table) (memory : Option MemoryState)
    (imported : Import) (sign : IntSign) (op : Math.Word → Math.Word → ArithmeticResult)
    (lhs rhs : Word) (x y : Math.Word) (dispatch : operation imported = some (.binary sign op))
    (left : readInt256 table sign lhs = .ok x) (right : readInt256 table sign rhs = .ok y) :
    invoke imported #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (arithmeticReply table sign (op x y)) := by
  simp [invoke, dispatch, execute, left, right, Bind.bind, Except.bind]

theorem invoke_counted (table : Table) (memory : Option MemoryState)
    (imported : Import) (sign : IntSign) (op : Math.Word → Math.U32 → ArithmeticResult)
    (lhs rhs : Word) (x : Math.Word) (n : Math.U32) (dispatch : operation imported = some (.counted sign op))
    (left : readInt256 table sign lhs = .ok x) (right : readU32 rhs = .ok n) :
    invoke imported #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (arithmeticReply table sign (op x n)) := by
  simp [invoke, dispatch, execute, left, right, Bind.bind, Except.bind]

theorem bytes_get_wire (table : Table) (memory : Option MemoryState)
    (token : Word) (i : BitVec 32) (bytes : ByteArray) (input : readBytes table token = .ok bytes) :
    invoke ⟨"b", "6", 0⟩ #[.i64 token, .i64 (Value.fromU32 i)] memory table =
      { result := match bytes.data[i.toNat]? with
          | none => .error (.hostError 4 1)
          | some byte => .ok (some (.i64 (Value.fromU32 (BitVec.ofNat 32 byte.toNat))))
        memory
        state := table } := by
  cases atIndex : bytes.data[i.toNat]? <;>
    simp [invoke, operation, execute, reply, input, atIndex, readU32, Value.fromU32,
      Value.tryU32, Bind.bind, Except.bind, Pure.pure, Except.pure] <;> rfl

theorem bytes_len_wire (table : Table) (memory : Option MemoryState)
    (token : Word) (bytes : ByteArray) (input : readBytes table token = .ok bytes) :
    invoke ⟨"b", "8", 0⟩ #[.i64 token] memory table =
      { result := .ok (some (.i64 (Value.fromU32 (BitVec.ofNat 32 bytes.size))))
        memory
        state := table } := by
  simp [invoke, operation, execute, reply, input, Bind.bind, Except.bind, Pure.pure, Except.pure]

end SorobanLean.Host.GuestInt256
