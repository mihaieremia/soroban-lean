import SorobanLean.Host.GuestBytes
import SorobanLean.Host.GuestError
import SorobanLean.Host.Int256Codec
import SorobanLean.Host.SymbolCodec
import SorobanLean.Host.ValueOrder

namespace SorobanLean.Host.GuestInt256

open SorobanLean.Wasm
open GuestObjects (IntSign Object Table)

abbrev Word := BitVec 64

abbrev Val := RuntimeVal

private abbrev unexpectedType := GuestObjects.unexpectedType

def intSmallTag : IntSign → Value.Tag
  | .unsigned => 12
  | .signed => 13

abbrev extendSmall := ScalarCodec.extendSmall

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

def encodeInt128 (table : Table) (sign : IntSign) (bits : BitVec 128) :
    Except Trap (Word × Table) :=
  encodeNumeric table sign bits (ScalarCodec.int128SmallTag sign) (.int128 sign bits)

def encodeTimepoint (table : Table) (bits : Word) : Except Trap (Word × Table) :=
  encodeNumeric table .unsigned bits ScalarCodec.timepointSmallTag
    (.timepoint (ScalarCodec.timepoint_obj_from_u64 bits))

def encodeDuration (table : Table) (bits : Word) : Except Trap (Word × Table) :=
  encodeNumeric table .unsigned bits ScalarCodec.durationSmallTag
    (.duration (ScalarCodec.duration_obj_from_u64 bits))

def readInt128Object (table : Table) (sign : IntSign) (wire : Word) : Except Trap (BitVec 128) := do
  if Value.rawTag wire != ScalarCodec.int128ObjectTag sign then throw GuestObjects.invalidValue
  let .int128 actual bits ← GuestObjects.lookup table wire | throw GuestObjects.invalidValue
  if actual != sign then throw GuestObjects.invalidValue
  return bits

def readTimepointObject (table : Table) (wire : Word) : Except Trap Word := do
  if Value.rawTag wire != ScalarCodec.timepointObjectTag then throw GuestObjects.invalidValue
  let .timepoint value ← GuestObjects.lookup table wire | throw GuestObjects.invalidValue
  return ScalarCodec.timepoint_obj_to_u64 value

def readDurationObject (table : Table) (wire : Word) : Except Trap Word := do
  if Value.rawTag wire != ScalarCodec.durationObjectTag then throw GuestObjects.invalidValue
  let .duration value ← GuestObjects.lookup table wire | throw GuestObjects.invalidValue
  return ScalarCodec.duration_obj_to_u64 value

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

abbrev readBytes := GuestObjects.readBytes
abbrev readU32 := GuestObjects.readU32

mutual
  /-- Check all decoded children before admitting the containing Soroban value. -/
  def validateDecodedValue : Val → Except Trap Unit
    | .symbol bytes => (SymbolCodec.validateObject bytes).map fun _ => ()
    | .error error => (GuestError.encode error).map fun _ => ()
    | .vector items => validateVectorItems items
    | .map entries => do
      validateMapItems entries
      let _ ← (MapModel.fromSorted (fun a b => .ok (ValueOrder.compareValues a b)) entries)
        |>.mapError GuestObjects.mapError
      return ()
    | _ => .ok ()

  private def validateVectorItems : List Val → Except Trap Unit
    | [] => .ok ()
    | item :: rest => do
      validateDecodedValue item
      validateVectorItems rest

  private def validateMapItems : List (Val × Val) → Except Trap Unit
    | [] => .ok ()
    | (key, value) :: rest => do
      validateDecodedValue key
      validateDecodedValue value
      validateMapItems rest
end

theorem admitted_map_keys_ordered (entries : List (Val × Val))
    (valid : validateDecodedValue (.map entries) = .ok ()) :
    MapModel.AdjacentSorted (fun a b => (.ok (ValueOrder.compareValues a b) : Except Trap Ordering))
      entries := by
  let cmp := fun a b => (.ok (ValueOrder.compareValues a b) : Except Trap Ordering)
  change MapModel.AdjacentSorted cmp entries
  rw [validateDecodedValue] at valid
  change (do
    validateMapItems entries
    let _ ← (MapModel.fromSorted cmp entries).mapError GuestObjects.mapError
    pure ()) = .ok () at valid
  cases children : validateMapItems entries <;>
    simp [children, Bind.bind, Except.bind, Pure.pure, Except.pure] at valid
  cases ordered : MapModel.fromSorted cmp entries with
  | error _ => simp [ordered, Except.mapError] at valid
  | ok result => exact ((MapModel.from_sorted_spec _ _ _).mp ordered).2.1

def encode (table : Table) : Val → Except Trap (Word × Table)
  | .void => .ok (Value.fromVoid, table)
  | .bool value => .ok (Value.fromBool value, table)
  | .error error => (GuestError.encode error).map (·, table)
  | .u32 bits => .ok (Value.fromU32 bits, table)
  | .i32 bits => .ok (Value.fromI32 bits, table)
  | .u64 bits => GuestObjects.encode table (.u64 bits)
  | .i64 bits => encodeI64 table bits
  | .int128 sign bits => encodeInt128 table sign bits
  | .int256 sign bits => encodeInt256 table sign bits
  | .timepoint bits => encodeTimepoint table bits
  | .duration bits => encodeDuration table bits
  | .bytes bytes => GuestObjects.alloc table (.bytes bytes)
  | .string bytes => GuestObjects.alloc table (.string bytes)
  | .address account => GuestObjects.encode table (.address account)
  | .contractAddress contractId => GuestObjects.alloc table (.contractAddress contractId)
  | .muxedAccount key id => GuestObjects.alloc table (.muxedAccount key id)
  | .muxedContract hash id => GuestObjects.alloc table (.muxedContract hash id)
  | .executableTag bytes => GuestObjects.alloc table (.executableTag bytes)
  | .symbol bytes => do
    match ← SymbolCodec.encode bytes with
    | .small word => return (word, table)
    | .object bytes => GuestObjects.alloc table (.symbol bytes)
  | .vector values => do
    validateDecodedValue (.vector values)
    GuestObjects.alloc table (.vector (values.map fun value => ⟨value, none⟩))
  | .map entries => do
    validateDecodedValue (.map entries)
    GuestObjects.alloc table (.map (entries.map fun (key, value) => (⟨key, none⟩, ⟨value, none⟩)))

/-- The runtime vector encoder allocates an object with the Soroban vector tag. -/
theorem encoded_vector_tag (table updated : GuestObjects.Table) (values : List RuntimeVal)
    (wire : Word) (encoded : encode table (.vector values) = .ok (wire, updated)) :
    wire &&& 255 = 75 := by
  change (validateDecodedValue (.vector values) >>= fun _ =>
    GuestObjects.alloc table (.vector (values.map fun value => ⟨value, none⟩))) = _ at encoded
  cases valid : validateDecodedValue (.vector values) with
  | error err => simp [valid, Bind.bind, Except.bind] at encoded
  | ok result =>
    simp only [valid, Bind.bind, Except.bind, GuestObjects.alloc] at encoded
    split at encoded
    · have sameWire : GuestObjects.reference table.size 75 = wire :=
        congrArg Prod.fst (Except.ok.inj encoded)
      subst wire
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_and]
      have tag := congrArg BitVec.toNat (GuestObjects.rawTag_reference table.size 75)
      change (GuestObjects.reference table.size 75).toNat &&& (2^8 - 1) = 75
      rw [Nat.and_two_pow_sub_one_eq_mod]
      exact tag
    · contradiction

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
  | 3 => (GuestError.decode wire).map .error
  | 4 => (readU32 wire).map .u32
  | 5 =>
    if Value.minor wire = 0 then .ok (.i32 (Value.major wire))
    else .error GuestObjects.invalidValue
  | 6 => .ok (.u64 (extendSmall .unsigned 64 (Value.body wire)))
  | 7 => .ok (.i64 (extendSmall .signed 64 (Value.body wire)))
  | 8 => .ok (.timepoint (extendSmall .unsigned 64 (Value.body wire)))
  | 9 => .ok (.duration (extendSmall .unsigned 64 (Value.body wire)))
  | 10 => .ok (.int128 .unsigned (extendSmall .unsigned 128 (Value.body wire)))
  | 11 => .ok (.int128 .signed (extendSmall .signed 128 (Value.body wire)))
  | 12 | 70 => (readInt256 table .unsigned wire).map (.int256 .unsigned)
  | 13 | 71 => (readInt256 table .signed wire).map (.int256 .signed)
  | 14 => (SymbolCodec.decodeSmall wire).map .symbol
  | 64 => (readU64Object table wire).map .u64
  | 65 => (readI64Object table wire).map .i64
  | 66 => (readTimepointObject table wire).map .timepoint
  | 67 => (readDurationObject table wire).map .duration
  | 68 => (readInt128Object table .unsigned wire).map (.int128 .unsigned)
  | 69 => (readInt128Object table .signed wire).map (.int128 .signed)
  | 72 => (readBytes table wire).map .bytes
  | 73 => (GuestObjects.readString table wire).map .string
  | 74 => (GuestObjects.readSymbolObject table wire).map .symbol
  | 75 => (GuestObjects.readVector table wire).map .vector
  | 76 => (GuestObjects.readMap table wire).map .map
  | 77 => GuestObjects.readAddress table wire
  | 78 => GuestObjects.readMuxedAddress table wire
  | 79 => (GuestObjects.readExecutableTag table wire).map .executableTag
  | _ => .error unexpectedType

theorem decode_encoded_executableTag (table : Table) (bytes : ByteArray)
    (capacity : table.size < 2^31) :
    decode (table.push (.executableTag bytes)) (GuestObjects.reference table.size 79) =
      .ok (.executableTag bytes) := by
  have found := GuestObjects.alloc_lookup table (.executableTag bytes) capacity
  change GuestObjects.lookup (table.push (.executableTag bytes))
    (GuestObjects.reference table.size 79#8) = .ok (.executableTag bytes) at found
  unfold decode
  simp only [GuestObjects.rawTag_reference]
  change (GuestObjects.readExecutableTag (table.push (.executableTag bytes))
    (GuestObjects.reference table.size 79)).map RuntimeVal.executableTag = .ok (.executableTag bytes)
  simp [GuestObjects.readExecutableTag, found, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Except.map]

theorem decode_encoded_muxed_account (table : Table) (key : BitVec 256) (id : Word)
    (capacity : table.size < 2^31) :
    decode (table.push (.muxedAccount key id)) (GuestObjects.reference table.size 78) =
      .ok (.muxedAccount key id) := by
  have found := GuestObjects.alloc_lookup table (.muxedAccount key id) capacity
  unfold decode
  rw [GuestObjects.rawTag_reference]
  change GuestObjects.readMuxedAddress (table.push (.muxedAccount key id))
    (GuestObjects.reference table.size 78) = .ok (.muxedAccount key id)
  unfold GuestObjects.readMuxedAddress
  rw [show GuestObjects.lookup (table.push (.muxedAccount key id))
    (GuestObjects.reference table.size 78) = .ok (.muxedAccount key id) from found] <;> rfl

theorem decode_encoded_muxed_contract (table : Table) (hash : BitVec 256) (id : Word)
    (capacity : table.size < 2^31) :
    decode (table.push (.muxedContract hash id)) (GuestObjects.reference table.size 78) =
      .ok (.muxedContract hash id) := by
  have found := GuestObjects.alloc_lookup table (.muxedContract hash id) capacity
  unfold decode
  rw [GuestObjects.rawTag_reference]
  change GuestObjects.readMuxedAddress (table.push (.muxedContract hash id))
    (GuestObjects.reference table.size 78) = .ok (.muxedContract hash id)
  unfold GuestObjects.readMuxedAddress
  rw [show GuestObjects.lookup (table.push (.muxedContract hash id))
    (GuestObjects.reference table.size 78) = .ok (.muxedContract hash id) from found] <;> rfl

theorem decode_encoded_vector (table : Table) (values : List RuntimeVal)
    (capacity : table.size < 2^31) :
    let entries := values.map fun value => (⟨value, none⟩ : GuestObjects.VectorEntry)
    decode (table.push (.vector entries)) (GuestObjects.reference table.size 75) =
      .ok (.vector values) := by
  let entries := values.map fun value => (⟨value, none⟩ : GuestObjects.VectorEntry)
  have found := GuestObjects.alloc_lookup table (.vector entries) capacity
  change GuestObjects.lookup (table.push (.vector entries))
      (GuestObjects.reference table.size 75) = .ok (.vector entries) at found
  change decode (table.push (.vector entries)) (GuestObjects.reference table.size 75) =
    .ok (.vector values)
  unfold decode
  rw [GuestObjects.rawTag_reference]
  change (GuestObjects.readVector (table.push (.vector entries))
    (GuestObjects.reference table.size 75)).map RuntimeVal.vector = Except.ok (RuntimeVal.vector values)
  unfold GuestObjects.readVector GuestObjects.vectorEntries
  rw [found]
  simp [entries, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, Function.comp_def]


theorem read_uint_small (body : Value.Body) (width : Nat) (fits : 56 ≤ width) :
    (extendSmall .unsigned width body).toNat = body.toNat :=
  ScalarCodec.read_uint_small body width fits

theorem read_int_small (body : Value.Body) (width : Nat) (fits : 56 ≤ width) :
    (extendSmall .signed width body).toInt = body.toInt :=
  ScalarCodec.read_int_small body width fits

theorem unsigned_fits_small {width : Nat} (bits : BitVec width) (widthBound : 56 ≤ width) :
    extendSmall .unsigned width (bits.setWidth 56) = bits ↔ bits.toNat < 2^56 :=
  ScalarCodec.unsigned_fits_small bits widthBound

theorem signed_fits_small {width : Nat} (bits : BitVec width) (widthBound : 56 ≤ width) :
    extendSmall .signed width (bits.setWidth 56) = bits ↔
      -(2^55 : Int) ≤ bits.toInt ∧ bits.toInt < 2^55 :=
  ScalarCodec.signed_fits_small bits widthBound

theorem encode_uint128_spec (table : Table) (bits : BitVec 128) :
    encodeInt128 table .unsigned bits =
      if bits.toNat < 2^56 then .ok (Value.pack (bits.setWidth 56) 10, table)
      else GuestObjects.alloc table (.int128 .unsigned bits) := by
  simp only [encodeInt128, encodeNumeric, unsigned_fits_small bits (by decide), ScalarCodec.int128SmallTag]

theorem encode_int128_spec (table : Table) (bits : BitVec 128) :
    encodeInt128 table .signed bits =
      if -(2^55 : Int) ≤ bits.toInt ∧ bits.toInt < 2^55 then
        .ok (Value.pack (bits.setWidth 56) 11, table)
      else GuestObjects.alloc table (.int128 .signed bits) := by
  simp only [encodeInt128, encodeNumeric, signed_fits_small bits (by decide), ScalarCodec.int128SmallTag]

theorem encode_timepoint_spec (table : Table) (bits : Word) :
    encodeTimepoint table bits =
      if bits.toNat < 2^56 then .ok (Value.pack (bits.setWidth 56) 8, table)
      else GuestObjects.alloc table (.timepoint (ScalarCodec.timepoint_obj_from_u64 bits)) := by
  simp only [encodeTimepoint, encodeNumeric, unsigned_fits_small bits (by decide), ScalarCodec.timepointSmallTag]

theorem encode_duration_spec (table : Table) (bits : Word) :
    encodeDuration table bits =
      if bits.toNat < 2^56 then .ok (Value.pack (bits.setWidth 56) 9, table)
      else GuestObjects.alloc table (.duration (ScalarCodec.duration_obj_from_u64 bits)) := by
  simp only [encodeDuration, encodeNumeric, unsigned_fits_small bits (by decide), ScalarCodec.durationSmallTag]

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

private def fromPieces128 : IntSign → Word → Word → BitVec 128
  | .unsigned => ScalarCodec.obj_from_u128_pieces
  | .signed => ScalarCodec.obj_from_i128_pieces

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
  | fromParts128 (sign : IntSign)
  | part128 (sign : IntSign) (get : BitVec 128 → Word)
  | makeTimepoint
  | readTimepoint
  | makeDuration
  | readDuration
  | fromParts (sign : IntSign)
  | part (sign : IntSign) (get : Math.Word → Word)
  | fromBE (sign : IntSign)
  | toBE (sign : IntSign)
  | binary (sign : IntSign) (op : Math.Word → Math.Word → ArithmeticResult)
  | counted (sign : IntSign) (op : Math.Word → Math.U32 → ArithmeticResult)

private def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "i", "_" => some .makeU64
  | "i", "0" => some .readU64
  | "i", "1" => some .makeI64
  | "i", "2" => some .readI64
  | "i", "3" => some (.fromParts128 .unsigned)
  | "i", "4" => some (.part128 .unsigned ScalarCodec.obj_to_u128_lo64)
  | "i", "5" => some (.part128 .unsigned ScalarCodec.obj_to_u128_hi64)
  | "i", "6" => some (.fromParts128 .signed)
  | "i", "7" => some (.part128 .signed ScalarCodec.obj_to_i128_lo64)
  | "i", "8" => some (.part128 .signed ScalarCodec.obj_to_i128_hi64)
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
  | "i", "D" => some .makeTimepoint
  | "i", "E" => some .readTimepoint
  | "i", "F" => some .makeDuration
  | "i", "G" => some .readDuration
  | "i", "H" => some (.binary .unsigned (nullable Math.u256_checked_add))
  | "i", "I" => some (.binary .unsigned (nullable Math.u256_checked_sub))
  | "i", "J" => some (.binary .unsigned (nullable Math.u256_checked_mul))
  | "i", "K" => some (.counted .unsigned (nullable Math.u256_checked_pow))
  | "i", "L" => some (.binary .signed (nullable Math.i256_checked_add))
  | "i", "M" => some (.binary .signed (nullable Math.i256_checked_sub))
  | "i", "N" => some (.binary .signed (nullable Math.i256_checked_mul))
  | "i", "O" => some (.counted .signed (nullable Math.i256_checked_pow))
  | _, _ => none

private def Operation.arity : Operation → Nat
  | .fromParts _ => 4
  | .fromParts128 _ => 2
  | .binary _ _ | .counted _ _ => 2
  | _ => 1

def supports (imported : Import) : Bool :=
  (operation imported).isSome || GuestBytes.supports imported

def link (wasm : Module) : Except Trap Unit := do
  for imported in wasm.imports do
    match operation imported with
    | none => GuestBytes.linkImport wasm imported
    | some op =>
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
  | .fromParts128 sign, [.i64 high, .i64 low] =>
    GuestObjects.alloc table (.int128 sign (fromPieces128 sign high low))
  | .part128 sign get, [.i64 token] =>
    (readInt128Object table sign token).map fun bits => (get bits, table)
  | .makeTimepoint, [.i64 bits] =>
    GuestObjects.alloc table (.timepoint (ScalarCodec.timepoint_obj_from_u64 bits))
  | .readTimepoint, [.i64 token] => (readTimepointObject table token).map (·, table)
  | .makeDuration, [.i64 bits] =>
    GuestObjects.alloc table (.duration (ScalarCodec.duration_obj_from_u64 bits))
  | .readDuration, [.i64 token] => (readDurationObject table token).map (·, table)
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
  | _, _ => .error .typeMismatch

private def reply (table : Table) (memory : Option MemoryState) :
    Except Trap (Word × Table) → VM.HostReply Table
  | .error error => { result := .error error, memory, state := table }
  | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }

def invoke : VM.Host Table := fun imported args memory table =>
  match operation imported with
  | none => GuestBytes.invoke imported args memory table
  | some op => reply table memory (execute table op args.toList)

def runExport (wasm : Module) (name : String) (args : List Val) (fuel : Nat := 10000) :
    Except Trap Val := do
  link wasm
  let mut table := #[]
  let mut argv := #[]
  for arg in args do
    let (wire, next) ← encode table arg
    table := next
    argv := argv.push (.i64 wire)
  let (result, next) ← VM.runExport wasm (GuestBytes.withVisibleMemory wasm invoke) table name argv fuel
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

theorem int128_from_pieces_wire (table : Table) (memory : Option MemoryState)
    (imported : Import) (sign : IntSign) (high low : Word)
    (dispatch : operation imported = some (.fromParts128 sign)) :
    invoke imported #[.i64 high, .i64 low] memory table =
      reply table memory (GuestObjects.alloc table (.int128 sign (fromPieces128 sign high low))) := by
  simp [invoke, dispatch, execute]

theorem int128_piece_wire (table : Table) (memory : Option MemoryState)
    (imported : Import) (sign : IntSign) (get : BitVec 128 → Word) (wire : Word)
    (dispatch : operation imported = some (.part128 sign get)) :
    invoke imported #[.i64 wire] memory table =
      reply table memory ((readInt128Object table sign wire).map fun bits => (get bits, table)) := by
  simp [invoke, dispatch, execute]

theorem read_int128_object_allocated (table : Table) (sign : IntSign) (bits : BitVec 128)
    (capacity : table.size < 2^31) :
    readInt128Object (table.push (.int128 sign bits)) sign
      (GuestObjects.reference table.size (ScalarCodec.int128ObjectTag sign)) = .ok bits := by
  have found := GuestObjects.alloc_lookup table (.int128 sign bits) capacity
  change GuestObjects.lookup (table.push (.int128 sign bits))
    (GuestObjects.reference table.size (ScalarCodec.int128ObjectTag sign)) = .ok (.int128 sign bits) at found
  simp [readInt128Object, found, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem timepoint_obj_from_u64_wire (table : Table) (memory : Option MemoryState) (bits : Word) :
    invoke ⟨"i", "D", 0⟩ #[.i64 bits] memory table =
      reply table memory (GuestObjects.alloc table (.timepoint (ScalarCodec.timepoint_obj_from_u64 bits))) :=
  rfl

theorem timepoint_obj_to_u64_wire (table : Table) (memory : Option MemoryState)
    (index : Nat) (value : ScalarCodec.TimepointObject) (capacity : index < 2^31)
    (found : table[index]? = some (.timepoint value)) :
    invoke ⟨"i", "E", 0⟩ #[.i64 (GuestObjects.reference index ScalarCodec.timepointObjectTag)]
        memory table =
      { result := .ok (some (.i64 (ScalarCodec.timepoint_obj_to_u64 value))), memory, state := table } := by
  simp [invoke, operation, execute, reply, readTimepointObject, GuestObjects.lookup_reference _ _ _ capacity,
    Object.tag, found, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map]

theorem duration_obj_from_u64_wire (table : Table) (memory : Option MemoryState) (bits : Word) :
    invoke ⟨"i", "F", 0⟩ #[.i64 bits] memory table =
      reply table memory (GuestObjects.alloc table (.duration (ScalarCodec.duration_obj_from_u64 bits))) :=
  rfl

theorem duration_obj_to_u64_wire (table : Table) (memory : Option MemoryState)
    (index : Nat) (value : ScalarCodec.DurationObject) (capacity : index < 2^31)
    (found : table[index]? = some (.duration value)) :
    invoke ⟨"i", "G", 0⟩ #[.i64 (GuestObjects.reference index ScalarCodec.durationObjectTag)]
        memory table =
      { result := .ok (some (.i64 (ScalarCodec.duration_obj_to_u64 value))), memory, state := table } := by
  simp [invoke, operation, execute, reply, readDurationObject, GuestObjects.lookup_reference _ _ _ capacity,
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

end SorobanLean.Host.GuestInt256
