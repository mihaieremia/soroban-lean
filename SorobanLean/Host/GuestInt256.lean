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

/-- A map with valid children, ordered keys, and a representable size passes value validation. -/
theorem validate_map_of_ordered_children (entries : List (Val × Val))
    (fits : entries.length < 2^32)
    (ordered : MapModel.AdjacentSorted
      (fun a b => (.ok (ValueOrder.compareValues a b) : Except Trap Ordering)) entries)
    (children : ∀ entry ∈ entries,
      validateDecodedValue entry.1 = .ok () ∧ validateDecodedValue entry.2 = .ok ()) :
    validateDecodedValue (.map entries) = .ok () := by
  have validItems (items : List (Val × Val))
      (valid : ∀ entry ∈ items,
        validateDecodedValue entry.1 = .ok () ∧ validateDecodedValue entry.2 = .ok ()) :
      validateMapItems items = .ok () := by
    induction items with
    | nil => rw [validateMapItems]
    | cons entry rest ih =>
      obtain ⟨key, value⟩ := valid entry (List.mem_cons_self)
      rw [validateMapItems, key, value]
      exact ih fun item member => valid item (List.mem_cons_of_mem entry member)
  let compare := fun a b => (.ok (ValueOrder.compareValues a b) : Except Trap Ordering)
  have sorted := (MapModel.from_sorted_spec compare entries entries).2 ⟨fits, ordered, rfl⟩
  rw [validateDecodedValue, validItems entries children, sorted]
  rfl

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

/-- Successful value encoding leaves existing objects in place and allocates at most one new object. -/
theorem encoded_table (table after : Table) (value : Val) (wire : Word)
    (encoded : encode table value = .ok (wire, after)) :
    after = table ∨ ∃ appended, after = table.push appended := by
  cases value <;> simp only [encode, encodeI64, encodeInt128, encodeInt256, encodeTimepoint,
    encodeDuration, encodeNumeric, GuestObjects.encode] at encoded
  all_goals first
    | exact GuestObjects.allocated_table table after _ wire encoded
    | exact Or.inl (Prod.mk.inj (Except.ok.inj encoded)).2.symm
    | split at encoded
      · exact Or.inl (Prod.mk.inj (Except.ok.inj encoded)).2.symm
      · exact GuestObjects.allocated_table table after _ wire encoded
    | skip
  case error value =>
    cases result : GuestError.encode value <;> simp [result, Except.map] at encoded
    exact Or.inl encoded.2.symm
  case symbol bytes =>
    cases result : SymbolCodec.encode bytes with
    | error error => simp [result, Bind.bind, Except.bind] at encoded
    | ok symbol =>
      cases symbol <;> simp only [result, Bind.bind, Except.bind, Pure.pure, Except.pure] at encoded
      · exact Or.inl (Prod.mk.inj (Except.ok.inj encoded)).2.symm
      · exact GuestObjects.allocated_table table after _ wire encoded
  case vector items =>
    cases valid : validateDecodedValue (.vector items) <;> simp [valid, Bind.bind, Except.bind] at encoded
    exact GuestObjects.allocated_table table after _ wire encoded
  case map entries =>
    cases valid : validateDecodedValue (.map entries) <;> simp [valid, Bind.bind, Except.bind] at encoded
    exact GuestObjects.allocated_table table after _ wire encoded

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

/-- An inline signed i128 decodes to the same bits in any object table. -/
theorem decode_signed_int128_inline (table : Table) (bits : BitVec 128)
    (fits : -(2^55 : Int) ≤ bits.toInt ∧ bits.toInt < 2^55) :
    decode table (Value.pack (bits.setWidth 56) 11) = .ok (.int128 .signed bits) := by
  unfold decode
  rw [Value.rawTag_pack]
  change Except.ok (RuntimeVal.int128 .signed
    (ScalarCodec.extendSmall .signed 128 (Value.body (Value.pack (bits.setWidth 56) 11)))) = _
  rw [Value.body_pack, (ScalarCodec.signed_fits_small bits (by decide)).2 fits]

/-- A live relative reference carrying signed i128 bits returns those bits. -/
theorem decode_signed_int128_reference (table : Table) (index : Nat) (bits : BitVec 128)
    (capacity : index < 2^31) (found : table[index]? = some (.int128 .signed bits)) :
    decode table (GuestObjects.reference index 69) = .ok (.int128 .signed bits) := by
  have live : GuestObjects.lookup table (GuestObjects.reference index 69#8) =
      .ok (.int128 .signed bits) := by
    rw [GuestObjects.lookup_reference _ _ _ capacity, found]
    rfl
  unfold decode
  rw [GuestObjects.rawTag_reference]
  change (readInt128Object table .signed (GuestObjects.reference index 69)).map
    (RuntimeVal.int128 .signed) = _
  simp [readInt128Object, ScalarCodec.int128ObjectTag, live, Bind.bind, Except.bind,
    Pure.pure, Except.pure, Except.map]

/-- Reading a relative map reference returns its stored keys and values. -/
theorem decode_map_reference (table : Table) (index : Nat) (fields : List (Val × Val))
    (capacity : index < 2^31)
    (found : table[index]? = some (.map (fields.map fun (key, value) => (⟨key, none⟩, ⟨value, none⟩)))) :
    decode table (GuestObjects.reference index 76) = .ok (.map fields) := by
  unfold decode
  rw [GuestObjects.rawTag_reference]
  change (GuestObjects.readMap table (GuestObjects.reference index 76)).map RuntimeVal.map = _
  unfold GuestObjects.readMap GuestObjects.mapEntries
  rw [GuestObjects.lookup_reference _ _ _ capacity, found]
  simp only [GuestObjects.Object.tag, ↓reduceIte, Bind.bind, Except.bind,
    Pure.pure, Except.pure, Except.map, List.map_map]
  congr 2
  simp [Function.comp_def]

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

def reply (table : Table) (memory : Option MemoryState) :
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

/-!
Import-pinned citations. Each arithmetic theorem names the guest import and
states the VM reply together with the `Host.Math` spec on the decoded words.
A `readInt256` or `readU32` error is proved separately: `execute` returns that
error and the arithmetic function is not applied. `operation` is discharged
inside the proof.
-/

private theorem binary_vm (field : String) (sign : IntSign)
    (op : Math.Word → Math.Word → ArithmeticResult)
    (table : Table) (memory : Option MemoryState) (lhs rhs : Word) (x y : Math.Word)
    (dispatch : operation ⟨"i", field, 0⟩ = some (.binary sign op))
    (left : readInt256 table sign lhs = .ok x) (right : readInt256 table sign rhs = .ok y) :
    invoke ⟨"i", field, 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (arithmeticReply table sign (op x y)) :=
  invoke_binary table memory ⟨"i", field, 0⟩ sign op lhs rhs x y dispatch left right

private theorem counted_vm (field : String) (sign : IntSign)
    (op : Math.Word → Math.U32 → ArithmeticResult)
    (table : Table) (memory : Option MemoryState) (lhs rhs : Word) (x : Math.Word) (n : Math.U32)
    (dispatch : operation ⟨"i", field, 0⟩ = some (.counted sign op))
    (left : readInt256 table sign lhs = .ok x) (right : readU32 rhs = .ok n) :
    invoke ⟨"i", field, 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (arithmeticReply table sign (op x n)) :=
  invoke_counted table memory ⟨"i", field, 0⟩ sign op lhs rhs x n dispatch left right

/-- A failed left read is the whole `execute` result. The arithmetic function is not applied. -/
private theorem binary_execute_left_failure (table : Table) (sign : IntSign)
    (op : Math.Word → Math.Word → ArithmeticResult) (lhs rhs : Word) (err : Trap)
    (left : readInt256 table sign lhs = .error err) :
    execute table (.binary sign op) [.i64 lhs, .i64 rhs] = .error err := by
  simp [execute, left, Bind.bind, Except.bind]

/-- A failed right read, after a successful left read, is the whole `execute` result.
The arithmetic function is not applied. -/
private theorem binary_execute_right_failure (table : Table) (sign : IntSign)
    (op : Math.Word → Math.Word → ArithmeticResult) (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table sign lhs = .ok x) (right : readInt256 table sign rhs = .error err) :
    execute table (.binary sign op) [.i64 lhs, .i64 rhs] = .error err := by
  simp [execute, left, right, Bind.bind, Except.bind]

/-- A failed left read is the whole counted `execute` result.
`readU32` is not evaluated, and the arithmetic function is not applied. -/
private theorem counted_execute_left_failure (table : Table) (sign : IntSign)
    (op : Math.Word → Math.U32 → ArithmeticResult) (lhs rhs : Word) (err : Trap)
    (left : readInt256 table sign lhs = .error err) :
    execute table (.counted sign op) [.i64 lhs, .i64 rhs] = .error err := by
  simp [execute, left, Bind.bind, Except.bind]

/-- A failed `readU32`, after a successful left read, is the whole counted `execute` result.
The arithmetic function is not applied. -/
private theorem counted_execute_right_failure (table : Table) (sign : IntSign)
    (op : Math.Word → Math.U32 → ArithmeticResult) (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table sign lhs = .ok x) (right : readU32 rhs = .error err) :
    execute table (.counted sign op) [.i64 lhs, .i64 rhs] = .error err := by
  simp [execute, left, right, Bind.bind, Except.bind]

private theorem binary_vm_left_failure (field : String) (sign : IntSign)
    (op : Math.Word → Math.Word → ArithmeticResult)
    (table : Table) (memory : Option MemoryState) (lhs rhs : Word) (err : Trap)
    (dispatch : operation ⟨"i", field, 0⟩ = some (.binary sign op))
    (left : readInt256 table sign lhs = .error err) :
    invoke ⟨"i", field, 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) := by
  have decoded := binary_execute_left_failure table sign op lhs rhs err left
  simp [invoke, dispatch, decoded]

private theorem binary_vm_right_failure (field : String) (sign : IntSign)
    (op : Math.Word → Math.Word → ArithmeticResult)
    (table : Table) (memory : Option MemoryState) (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (dispatch : operation ⟨"i", field, 0⟩ = some (.binary sign op))
    (left : readInt256 table sign lhs = .ok x) (right : readInt256 table sign rhs = .error err) :
    invoke ⟨"i", field, 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) := by
  have decoded := binary_execute_right_failure table sign op lhs rhs x err left right
  simp [invoke, dispatch, decoded]

private theorem counted_vm_left_failure (field : String) (sign : IntSign)
    (op : Math.Word → Math.U32 → ArithmeticResult)
    (table : Table) (memory : Option MemoryState) (lhs rhs : Word) (err : Trap)
    (dispatch : operation ⟨"i", field, 0⟩ = some (.counted sign op))
    (left : readInt256 table sign lhs = .error err) :
    invoke ⟨"i", field, 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) := by
  have decoded := counted_execute_left_failure table sign op lhs rhs err left
  simp [invoke, dispatch, decoded]

private theorem counted_vm_right_failure (field : String) (sign : IntSign)
    (op : Math.Word → Math.U32 → ArithmeticResult)
    (table : Table) (memory : Option MemoryState) (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (dispatch : operation ⟨"i", field, 0⟩ = some (.counted sign op))
    (left : readInt256 table sign lhs = .ok x) (right : readU32 rhs = .error err) :
    invoke ⟨"i", field, 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) := by
  have decoded := counted_execute_right_failure table sign op lhs rhs x err left right
  simp [invoke, dispatch, decoded]

theorem i256_add_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : Math.Word)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readInt256 table .signed rhs = .ok y) :
    invoke ⟨"i", "v", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .signed ((Math.i256_add x y).map some)) ∧
      (Math.i256_add x y).map BitVec.toInt =
        Math.arithmeticResult (Math.signedRange (x.toInt + y.toInt)) := by
  refine ⟨?_, Math.i256_add_spec x y⟩
  simpa [trapping] using
    binary_vm "v" .signed (trapping Math.i256_add) table memory lhs rhs x y rfl left right

theorem i256_sub_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : Math.Word)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readInt256 table .signed rhs = .ok y) :
    invoke ⟨"i", "w", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .signed ((Math.i256_sub x y).map some)) ∧
      (Math.i256_sub x y).map BitVec.toInt =
        Math.arithmeticResult (Math.signedRange (x.toInt - y.toInt)) := by
  refine ⟨?_, Math.i256_sub_spec x y⟩
  simpa [trapping] using
    binary_vm "w" .signed (trapping Math.i256_sub) table memory lhs rhs x y rfl left right

theorem i256_mul_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : Math.Word)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readInt256 table .signed rhs = .ok y) :
    invoke ⟨"i", "x", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .signed ((Math.i256_mul x y).map some)) ∧
      (Math.i256_mul x y).map BitVec.toInt =
        Math.arithmeticResult (Math.signedRange (x.toInt * y.toInt)) := by
  refine ⟨?_, Math.i256_mul_spec x y⟩
  simpa [trapping] using
    binary_vm "x" .signed (trapping Math.i256_mul) table memory lhs rhs x y rfl left right

theorem i256_div_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : Math.Word)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readInt256 table .signed rhs = .ok y) :
    invoke ⟨"i", "y", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .signed ((Math.i256_div x y).map some)) ∧
      (Math.i256_div x y).map BitVec.toInt =
        if Math.invalidSignedDivision x y then .error .arithDomain else .ok (x.toInt.tdiv y.toInt) := by
  refine ⟨?_, Math.i256_div_spec x y⟩
  simpa [trapping] using
    binary_vm "y" .signed (trapping Math.i256_div) table memory lhs rhs x y rfl left right

theorem i256_rem_euclid_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : Math.Word)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readInt256 table .signed rhs = .ok y) :
    invoke ⟨"i", "z", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .signed ((Math.i256_rem_euclid x y).map some)) ∧
      (Math.i256_rem_euclid x y).map BitVec.toInt =
        if Math.invalidSignedDivision x y then .error .arithDomain else .ok (x.toInt % y.toInt) := by
  refine ⟨?_, Math.i256_rem_euclid_spec x y⟩
  simpa [trapping] using
    binary_vm "z" .signed (trapping Math.i256_rem_euclid) table memory lhs rhs x y rfl left right

theorem u256_add_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : Math.Word)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readInt256 table .unsigned rhs = .ok y) :
    invoke ⟨"i", "n", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .unsigned ((Math.u256_add x y).map some)) ∧
      (Math.u256_add x y).map BitVec.toNat =
        Math.arithmeticResult (Math.unsignedRange (x.toNat + y.toNat)) := by
  refine ⟨?_, Math.u256_add_spec x y⟩
  simpa [trapping] using
    binary_vm "n" .unsigned (trapping Math.u256_add) table memory lhs rhs x y rfl left right

theorem u256_sub_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : Math.Word)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readInt256 table .unsigned rhs = .ok y) :
    invoke ⟨"i", "o", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .unsigned ((Math.u256_sub x y).map some)) ∧
      (Math.u256_sub x y).map BitVec.toNat =
        Math.arithmeticResult (if y.toNat ≤ x.toNat then some (x.toNat - y.toNat) else none) := by
  refine ⟨?_, Math.u256_sub_spec x y⟩
  simpa [trapping] using
    binary_vm "o" .unsigned (trapping Math.u256_sub) table memory lhs rhs x y rfl left right

theorem u256_mul_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : Math.Word)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readInt256 table .unsigned rhs = .ok y) :
    invoke ⟨"i", "p", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .unsigned ((Math.u256_mul x y).map some)) ∧
      (Math.u256_mul x y).map BitVec.toNat =
        Math.arithmeticResult (Math.unsignedRange (x.toNat * y.toNat)) := by
  refine ⟨?_, Math.u256_mul_spec x y⟩
  simpa [trapping] using
    binary_vm "p" .unsigned (trapping Math.u256_mul) table memory lhs rhs x y rfl left right

theorem u256_div_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : Math.Word)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readInt256 table .unsigned rhs = .ok y) :
    invoke ⟨"i", "q", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .unsigned ((Math.u256_div x y).map some)) ∧
      (Math.u256_div x y).map BitVec.toNat =
        if y.toNat = 0 then .error .arithDomain else .ok (x.toNat / y.toNat) := by
  refine ⟨?_, Math.u256_div_spec x y⟩
  simpa [trapping] using
    binary_vm "q" .unsigned (trapping Math.u256_div) table memory lhs rhs x y rfl left right

theorem u256_rem_euclid_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : Math.Word)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readInt256 table .unsigned rhs = .ok y) :
    invoke ⟨"i", "r", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .unsigned ((Math.u256_rem_euclid x y).map some)) ∧
      (Math.u256_rem_euclid x y).map BitVec.toNat =
        if y.toNat = 0 then .error .arithDomain else .ok (x.toNat % y.toNat) := by
  refine ⟨?_, Math.u256_rem_euclid_spec x y⟩
  simpa [trapping] using
    binary_vm "r" .unsigned (trapping Math.u256_rem_euclid) table memory lhs rhs x y rfl left right

theorem i256_pow_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (n : Math.U32)
    (left : readInt256 table .signed lhs = .ok x) (right : readU32 rhs = .ok n) :
    invoke ⟨"i", "A", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .signed ((Math.i256_pow x n).map some)) ∧
      (Math.i256_pow x n).map BitVec.toInt =
        Math.arithmeticResult (Math.signedRange (x.toInt ^ n.toNat)) := by
  refine ⟨?_, Math.i256_pow_spec x n⟩
  simpa [trapping] using
    counted_vm "A" .signed (trapping Math.i256_pow) table memory lhs rhs x n rfl left right

theorem i256_shl_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (n : Math.U32)
    (left : readInt256 table .signed lhs = .ok x) (right : readU32 rhs = .ok n) :
    invoke ⟨"i", "B", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .signed ((Math.i256_shl x n).map some)) ∧
      (Math.i256_shl x n).map BitVec.toInt =
        if n.toNat < 256 then .ok ((x.toInt <<< n.toNat).bmod (2 ^ 256)) else .error .arithDomain := by
  refine ⟨?_, Math.i256_shl_spec x n⟩
  simpa [trapping] using
    counted_vm "B" .signed (trapping Math.i256_shl) table memory lhs rhs x n rfl left right

theorem i256_shr_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (n : Math.U32)
    (left : readInt256 table .signed lhs = .ok x) (right : readU32 rhs = .ok n) :
    invoke ⟨"i", "C", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .signed ((Math.i256_shr x n).map some)) ∧
      (Math.i256_shr x n).map BitVec.toInt =
        if n.toNat < 256 then .ok (x.toInt >>> n.toNat) else .error .arithDomain := by
  refine ⟨?_, Math.i256_shr_spec x n⟩
  simpa [trapping] using
    counted_vm "C" .signed (trapping Math.i256_shr) table memory lhs rhs x n rfl left right

theorem u256_pow_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (n : Math.U32)
    (left : readInt256 table .unsigned lhs = .ok x) (right : readU32 rhs = .ok n) :
    invoke ⟨"i", "s", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .unsigned ((Math.u256_pow x n).map some)) ∧
      (Math.u256_pow x n).map BitVec.toNat =
        Math.arithmeticResult (Math.unsignedRange (x.toNat ^ n.toNat)) := by
  refine ⟨?_, Math.u256_pow_spec x n⟩
  simpa [trapping] using
    counted_vm "s" .unsigned (trapping Math.u256_pow) table memory lhs rhs x n rfl left right

theorem u256_shl_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (n : Math.U32)
    (left : readInt256 table .unsigned lhs = .ok x) (right : readU32 rhs = .ok n) :
    invoke ⟨"i", "t", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .unsigned ((Math.u256_shl x n).map some)) ∧
      (Math.u256_shl x n).map BitVec.toNat =
        if n.toNat < 256 then .ok ((x.toNat * 2 ^ n.toNat) % 2 ^ 256) else .error .arithDomain := by
  refine ⟨?_, Math.u256_shl_spec x n⟩
  simpa [trapping] using
    counted_vm "t" .unsigned (trapping Math.u256_shl) table memory lhs rhs x n rfl left right

theorem u256_shr_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (n : Math.U32)
    (left : readInt256 table .unsigned lhs = .ok x) (right : readU32 rhs = .ok n) :
    invoke ⟨"i", "u", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .unsigned ((Math.u256_shr x n).map some)) ∧
      (Math.u256_shr x n).map BitVec.toNat =
        if n.toNat < 256 then .ok (x.toNat / 2 ^ n.toNat) else .error .arithDomain := by
  refine ⟨?_, Math.u256_shr_spec x n⟩
  simpa [trapping] using
    counted_vm "u" .unsigned (trapping Math.u256_shr) table memory lhs rhs x n rfl left right

theorem i256_checked_add_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : Math.Word)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readInt256 table .signed rhs = .ok y) :
    invoke ⟨"i", "L", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .signed (.ok (Math.i256_checked_add x y))) ∧
      (Math.i256_checked_add x y).map BitVec.toInt = Math.signedRange (x.toInt + y.toInt) := by
  refine ⟨?_, Math.i256_checked_add_spec x y⟩
  simpa [nullable] using
    binary_vm "L" .signed (nullable Math.i256_checked_add) table memory lhs rhs x y rfl left right

theorem i256_checked_sub_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : Math.Word)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readInt256 table .signed rhs = .ok y) :
    invoke ⟨"i", "M", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .signed (.ok (Math.i256_checked_sub x y))) ∧
      (Math.i256_checked_sub x y).map BitVec.toInt = Math.signedRange (x.toInt - y.toInt) := by
  refine ⟨?_, Math.i256_checked_sub_spec x y⟩
  simpa [nullable] using
    binary_vm "M" .signed (nullable Math.i256_checked_sub) table memory lhs rhs x y rfl left right

theorem i256_checked_mul_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : Math.Word)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readInt256 table .signed rhs = .ok y) :
    invoke ⟨"i", "N", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .signed (.ok (Math.i256_checked_mul x y))) ∧
      (Math.i256_checked_mul x y).map BitVec.toInt = Math.signedRange (x.toInt * y.toInt) := by
  refine ⟨?_, Math.i256_checked_mul_spec x y⟩
  simpa [nullable] using
    binary_vm "N" .signed (nullable Math.i256_checked_mul) table memory lhs rhs x y rfl left right

theorem i256_checked_pow_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (n : Math.U32)
    (left : readInt256 table .signed lhs = .ok x) (right : readU32 rhs = .ok n) :
    invoke ⟨"i", "O", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .signed (.ok (Math.i256_checked_pow x n))) ∧
      (Math.i256_checked_pow x n).map BitVec.toInt = Math.signedRange (x.toInt ^ n.toNat) := by
  refine ⟨?_, Math.i256_checked_pow_spec x n⟩
  simpa [nullable] using
    counted_vm "O" .signed (nullable Math.i256_checked_pow) table memory lhs rhs x n rfl left right

theorem u256_checked_add_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : Math.Word)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readInt256 table .unsigned rhs = .ok y) :
    invoke ⟨"i", "H", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .unsigned (.ok (Math.u256_checked_add x y))) ∧
      (Math.u256_checked_add x y).map BitVec.toNat = Math.unsignedRange (x.toNat + y.toNat) := by
  refine ⟨?_, Math.u256_checked_add_spec x y⟩
  simpa [nullable] using
    binary_vm "H" .unsigned (nullable Math.u256_checked_add) table memory lhs rhs x y rfl left right

theorem u256_checked_sub_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : Math.Word)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readInt256 table .unsigned rhs = .ok y) :
    invoke ⟨"i", "I", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .unsigned (.ok (Math.u256_checked_sub x y))) ∧
      (Math.u256_checked_sub x y).map BitVec.toNat =
        if y.toNat ≤ x.toNat then some (x.toNat - y.toNat) else none := by
  refine ⟨?_, Math.u256_checked_sub_spec x y⟩
  simpa [nullable] using
    binary_vm "I" .unsigned (nullable Math.u256_checked_sub) table memory lhs rhs x y rfl left right

theorem u256_checked_mul_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : Math.Word)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readInt256 table .unsigned rhs = .ok y) :
    invoke ⟨"i", "J", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .unsigned (.ok (Math.u256_checked_mul x y))) ∧
      (Math.u256_checked_mul x y).map BitVec.toNat = Math.unsignedRange (x.toNat * y.toNat) := by
  refine ⟨?_, Math.u256_checked_mul_spec x y⟩
  simpa [nullable] using
    binary_vm "J" .unsigned (nullable Math.u256_checked_mul) table memory lhs rhs x y rfl left right

theorem u256_checked_pow_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (n : Math.U32)
    (left : readInt256 table .unsigned lhs = .ok x) (right : readU32 rhs = .ok n) :
    invoke ⟨"i", "K", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
        reply table memory (arithmeticReply table .unsigned (.ok (Math.u256_checked_pow x n))) ∧
      (Math.u256_checked_pow x n).map BitVec.toNat = Math.unsignedRange (x.toNat ^ n.toNat) := by
  refine ⟨?_, Math.u256_checked_pow_spec x n⟩
  simpa [nullable] using
    counted_vm "K" .unsigned (nullable Math.u256_checked_pow) table memory lhs rhs x n rfl left right

/-!
Decode failures for the pinned binary and counted imports `i/n` through `i/O`.
When the left `readInt256` fails, or the right `readInt256` (binary) or `readU32`
(counted) fails after a successful left read, `execute` returns that error.
`invoke` is `reply` of that error, and the arithmetic function is not applied.
`i/D` through `i/G` are not binary or counted imports.
-/

theorem i256_add_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .signed lhs = .error err) :
    invoke ⟨"i", "v", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_left_failure "v" .signed (trapping Math.i256_add) table memory lhs rhs err rfl left

theorem i256_add_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readInt256 table .signed rhs = .error err) :
    invoke ⟨"i", "v", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_right_failure "v" .signed (trapping Math.i256_add) table memory lhs rhs x err rfl left right

theorem i256_sub_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .signed lhs = .error err) :
    invoke ⟨"i", "w", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_left_failure "w" .signed (trapping Math.i256_sub) table memory lhs rhs err rfl left

theorem i256_sub_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readInt256 table .signed rhs = .error err) :
    invoke ⟨"i", "w", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_right_failure "w" .signed (trapping Math.i256_sub) table memory lhs rhs x err rfl left right

theorem i256_mul_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .signed lhs = .error err) :
    invoke ⟨"i", "x", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_left_failure "x" .signed (trapping Math.i256_mul) table memory lhs rhs err rfl left

theorem i256_mul_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readInt256 table .signed rhs = .error err) :
    invoke ⟨"i", "x", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_right_failure "x" .signed (trapping Math.i256_mul) table memory lhs rhs x err rfl left right

theorem i256_div_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .signed lhs = .error err) :
    invoke ⟨"i", "y", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_left_failure "y" .signed (trapping Math.i256_div) table memory lhs rhs err rfl left

theorem i256_div_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readInt256 table .signed rhs = .error err) :
    invoke ⟨"i", "y", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_right_failure "y" .signed (trapping Math.i256_div) table memory lhs rhs x err rfl left right

theorem i256_rem_euclid_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .signed lhs = .error err) :
    invoke ⟨"i", "z", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_left_failure "z" .signed (trapping Math.i256_rem_euclid) table memory lhs rhs err rfl left

theorem i256_rem_euclid_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readInt256 table .signed rhs = .error err) :
    invoke ⟨"i", "z", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_right_failure "z" .signed (trapping Math.i256_rem_euclid) table memory lhs rhs x err rfl left right

theorem u256_add_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .error err) :
    invoke ⟨"i", "n", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_left_failure "n" .unsigned (trapping Math.u256_add) table memory lhs rhs err rfl left

theorem u256_add_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readInt256 table .unsigned rhs = .error err) :
    invoke ⟨"i", "n", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_right_failure "n" .unsigned (trapping Math.u256_add) table memory lhs rhs x err rfl left right

theorem u256_sub_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .error err) :
    invoke ⟨"i", "o", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_left_failure "o" .unsigned (trapping Math.u256_sub) table memory lhs rhs err rfl left

theorem u256_sub_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readInt256 table .unsigned rhs = .error err) :
    invoke ⟨"i", "o", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_right_failure "o" .unsigned (trapping Math.u256_sub) table memory lhs rhs x err rfl left right

theorem u256_mul_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .error err) :
    invoke ⟨"i", "p", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_left_failure "p" .unsigned (trapping Math.u256_mul) table memory lhs rhs err rfl left

theorem u256_mul_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readInt256 table .unsigned rhs = .error err) :
    invoke ⟨"i", "p", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_right_failure "p" .unsigned (trapping Math.u256_mul) table memory lhs rhs x err rfl left right

theorem u256_div_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .error err) :
    invoke ⟨"i", "q", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_left_failure "q" .unsigned (trapping Math.u256_div) table memory lhs rhs err rfl left

theorem u256_div_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readInt256 table .unsigned rhs = .error err) :
    invoke ⟨"i", "q", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_right_failure "q" .unsigned (trapping Math.u256_div) table memory lhs rhs x err rfl left right

theorem u256_rem_euclid_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .error err) :
    invoke ⟨"i", "r", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_left_failure "r" .unsigned (trapping Math.u256_rem_euclid) table memory lhs rhs err rfl left

theorem u256_rem_euclid_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readInt256 table .unsigned rhs = .error err) :
    invoke ⟨"i", "r", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_right_failure "r" .unsigned (trapping Math.u256_rem_euclid) table memory lhs rhs x err rfl left right

theorem i256_pow_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .signed lhs = .error err) :
    invoke ⟨"i", "A", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  counted_vm_left_failure "A" .signed (trapping Math.i256_pow) table memory lhs rhs err rfl left

theorem i256_pow_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readU32 rhs = .error err) :
    invoke ⟨"i", "A", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  counted_vm_right_failure "A" .signed (trapping Math.i256_pow) table memory lhs rhs x err rfl left right

theorem i256_shl_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .signed lhs = .error err) :
    invoke ⟨"i", "B", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  counted_vm_left_failure "B" .signed (trapping Math.i256_shl) table memory lhs rhs err rfl left

theorem i256_shl_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readU32 rhs = .error err) :
    invoke ⟨"i", "B", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  counted_vm_right_failure "B" .signed (trapping Math.i256_shl) table memory lhs rhs x err rfl left right

theorem i256_shr_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .signed lhs = .error err) :
    invoke ⟨"i", "C", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  counted_vm_left_failure "C" .signed (trapping Math.i256_shr) table memory lhs rhs err rfl left

theorem i256_shr_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readU32 rhs = .error err) :
    invoke ⟨"i", "C", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  counted_vm_right_failure "C" .signed (trapping Math.i256_shr) table memory lhs rhs x err rfl left right

theorem u256_pow_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .error err) :
    invoke ⟨"i", "s", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  counted_vm_left_failure "s" .unsigned (trapping Math.u256_pow) table memory lhs rhs err rfl left

theorem u256_pow_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readU32 rhs = .error err) :
    invoke ⟨"i", "s", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  counted_vm_right_failure "s" .unsigned (trapping Math.u256_pow) table memory lhs rhs x err rfl left right

theorem u256_shl_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .error err) :
    invoke ⟨"i", "t", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  counted_vm_left_failure "t" .unsigned (trapping Math.u256_shl) table memory lhs rhs err rfl left

theorem u256_shl_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readU32 rhs = .error err) :
    invoke ⟨"i", "t", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  counted_vm_right_failure "t" .unsigned (trapping Math.u256_shl) table memory lhs rhs x err rfl left right

theorem u256_shr_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .error err) :
    invoke ⟨"i", "u", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  counted_vm_left_failure "u" .unsigned (trapping Math.u256_shr) table memory lhs rhs err rfl left

theorem u256_shr_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readU32 rhs = .error err) :
    invoke ⟨"i", "u", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  counted_vm_right_failure "u" .unsigned (trapping Math.u256_shr) table memory lhs rhs x err rfl left right

theorem i256_checked_add_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .signed lhs = .error err) :
    invoke ⟨"i", "L", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_left_failure "L" .signed (nullable Math.i256_checked_add) table memory lhs rhs err rfl left

theorem i256_checked_add_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readInt256 table .signed rhs = .error err) :
    invoke ⟨"i", "L", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_right_failure "L" .signed (nullable Math.i256_checked_add) table memory lhs rhs x err rfl left right

theorem i256_checked_sub_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .signed lhs = .error err) :
    invoke ⟨"i", "M", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_left_failure "M" .signed (nullable Math.i256_checked_sub) table memory lhs rhs err rfl left

theorem i256_checked_sub_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readInt256 table .signed rhs = .error err) :
    invoke ⟨"i", "M", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_right_failure "M" .signed (nullable Math.i256_checked_sub) table memory lhs rhs x err rfl left right

theorem i256_checked_mul_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .signed lhs = .error err) :
    invoke ⟨"i", "N", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_left_failure "N" .signed (nullable Math.i256_checked_mul) table memory lhs rhs err rfl left

theorem i256_checked_mul_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readInt256 table .signed rhs = .error err) :
    invoke ⟨"i", "N", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_right_failure "N" .signed (nullable Math.i256_checked_mul) table memory lhs rhs x err rfl left right

theorem i256_checked_pow_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .signed lhs = .error err) :
    invoke ⟨"i", "O", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  counted_vm_left_failure "O" .signed (nullable Math.i256_checked_pow) table memory lhs rhs err rfl left

theorem i256_checked_pow_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .signed lhs = .ok x)
    (right : readU32 rhs = .error err) :
    invoke ⟨"i", "O", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  counted_vm_right_failure "O" .signed (nullable Math.i256_checked_pow) table memory lhs rhs x err rfl left right

theorem u256_checked_add_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .error err) :
    invoke ⟨"i", "H", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_left_failure "H" .unsigned (nullable Math.u256_checked_add) table memory lhs rhs err rfl left

theorem u256_checked_add_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readInt256 table .unsigned rhs = .error err) :
    invoke ⟨"i", "H", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_right_failure "H" .unsigned (nullable Math.u256_checked_add) table memory lhs rhs x err rfl left right

theorem u256_checked_sub_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .error err) :
    invoke ⟨"i", "I", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_left_failure "I" .unsigned (nullable Math.u256_checked_sub) table memory lhs rhs err rfl left

theorem u256_checked_sub_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readInt256 table .unsigned rhs = .error err) :
    invoke ⟨"i", "I", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_right_failure "I" .unsigned (nullable Math.u256_checked_sub) table memory lhs rhs x err rfl left right

theorem u256_checked_mul_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .error err) :
    invoke ⟨"i", "J", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_left_failure "J" .unsigned (nullable Math.u256_checked_mul) table memory lhs rhs err rfl left

theorem u256_checked_mul_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readInt256 table .unsigned rhs = .error err) :
    invoke ⟨"i", "J", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  binary_vm_right_failure "J" .unsigned (nullable Math.u256_checked_mul) table memory lhs rhs x err rfl left right

theorem u256_checked_pow_vm_left_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .error err) :
    invoke ⟨"i", "K", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  counted_vm_left_failure "K" .unsigned (nullable Math.u256_checked_pow) table memory lhs rhs err rfl left

theorem u256_checked_pow_vm_right_decode_failure (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x : Math.Word) (err : Trap)
    (left : readInt256 table .unsigned lhs = .ok x)
    (right : readU32 rhs = .error err) :
    invoke ⟨"i", "K", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (.error err) :=
  counted_vm_right_failure "K" .unsigned (nullable Math.u256_checked_pow) table memory lhs rhs x err rfl left right

theorem obj_from_i64_is_make (table : Table) (memory : Option MemoryState) (bits : Word) :
    invoke ⟨"i", "1", 0⟩ #[.i64 bits] memory table =
      reply table memory (GuestObjects.alloc table (.i64 bits)) := by
  simp [invoke, operation, execute]

theorem obj_to_i64_is_read (table : Table) (memory : Option MemoryState)
    (index : Nat) (bits : Word) (capacity : index < 2^31)
    (found : table[index]? = some (.i64 bits)) :
    invoke ⟨"i", "2", 0⟩ #[.i64 (GuestObjects.reference index 65)] memory table =
      { result := .ok (some (.i64 bits)), memory, state := table } :=
  obj_to_i64_wire table memory index bits capacity found

theorem u128_from_pieces_vm (table : Table) (memory : Option MemoryState) (high low : Word) :
    invoke ⟨"i", "3", 0⟩ #[.i64 high, .i64 low] memory table =
      reply table memory (GuestObjects.alloc table
        (.int128 .unsigned (fromPieces128 .unsigned high low))) :=
  int128_from_pieces_wire table memory ⟨"i", "3", 0⟩ .unsigned high low rfl

theorem i128_from_pieces_vm (table : Table) (memory : Option MemoryState) (high low : Word) :
    invoke ⟨"i", "6", 0⟩ #[.i64 high, .i64 low] memory table =
      reply table memory (GuestObjects.alloc table
        (.int128 .signed (fromPieces128 .signed high low))) :=
  int128_from_pieces_wire table memory ⟨"i", "6", 0⟩ .signed high low rfl

theorem u128_lo_vm (table : Table) (memory : Option MemoryState) (wire : Word) :
    invoke ⟨"i", "4", 0⟩ #[.i64 wire] memory table =
      reply table memory ((readInt128Object table .unsigned wire).map fun bits =>
        (ScalarCodec.obj_to_u128_lo64 bits, table)) :=
  int128_piece_wire table memory ⟨"i", "4", 0⟩ .unsigned ScalarCodec.obj_to_u128_lo64 wire rfl

theorem u128_hi_vm (table : Table) (memory : Option MemoryState) (wire : Word) :
    invoke ⟨"i", "5", 0⟩ #[.i64 wire] memory table =
      reply table memory ((readInt128Object table .unsigned wire).map fun bits =>
        (ScalarCodec.obj_to_u128_hi64 bits, table)) :=
  int128_piece_wire table memory ⟨"i", "5", 0⟩ .unsigned ScalarCodec.obj_to_u128_hi64 wire rfl

theorem i128_lo_vm (table : Table) (memory : Option MemoryState) (wire : Word) :
    invoke ⟨"i", "7", 0⟩ #[.i64 wire] memory table =
      reply table memory ((readInt128Object table .signed wire).map fun bits =>
        (ScalarCodec.obj_to_i128_lo64 bits, table)) :=
  int128_piece_wire table memory ⟨"i", "7", 0⟩ .signed ScalarCodec.obj_to_i128_lo64 wire rfl

theorem i128_hi_vm (table : Table) (memory : Option MemoryState) (wire : Word) :
    invoke ⟨"i", "8", 0⟩ #[.i64 wire] memory table =
      reply table memory ((readInt128Object table .signed wire).map fun bits =>
        (ScalarCodec.obj_to_i128_hi64 bits, table)) :=
  int128_piece_wire table memory ⟨"i", "8", 0⟩ .signed ScalarCodec.obj_to_i128_hi64 wire rfl

theorem u256_from_pieces_vm (table : Table) (memory : Option MemoryState) (hh hl lh ll : Word) :
    invoke ⟨"i", "9", 0⟩ #[.i64 hh, .i64 hl, .i64 lh, .i64 ll] memory table =
      reply table memory (GuestObjects.alloc table
        (.int256 .unsigned (fromPieces .unsigned hh hl lh ll))) :=
  invoke_from_parts table memory ⟨"i", "9", 0⟩ .unsigned hh hl lh ll rfl

theorem i256_from_pieces_vm (table : Table) (memory : Option MemoryState) (hh hl lh ll : Word) :
    invoke ⟨"i", "g", 0⟩ #[.i64 hh, .i64 hl, .i64 lh, .i64 ll] memory table =
      reply table memory (GuestObjects.alloc table
        (.int256 .signed (fromPieces .signed hh hl lh ll))) :=
  invoke_from_parts table memory ⟨"i", "g", 0⟩ .signed hh hl lh ll rfl

theorem u256_from_be_vm (table : Table) (memory : Option MemoryState)
    (token : Word) (bytes : ByteArray) (input : readBytes table token = .ok bytes) :
    invoke ⟨"i", "a", 0⟩ #[.i64 token] memory table =
      reply table memory (fromBytes .unsigned bytes >>= encodeInt256 table .unsigned) :=
  invoke_from_be table memory ⟨"i", "a", 0⟩ .unsigned token bytes rfl input

theorem i256_from_be_vm (table : Table) (memory : Option MemoryState)
    (token : Word) (bytes : ByteArray) (input : readBytes table token = .ok bytes) :
    invoke ⟨"i", "h", 0⟩ #[.i64 token] memory table =
      reply table memory (fromBytes .signed bytes >>= encodeInt256 table .signed) :=
  invoke_from_be table memory ⟨"i", "h", 0⟩ .signed token bytes rfl input

theorem u256_to_be_vm (table : Table) (memory : Option MemoryState)
    (token : Word) (bits : Math.Word) (input : readInt256 table .unsigned token = .ok bits) :
    invoke ⟨"i", "b", 0⟩ #[.i64 token] memory table =
      reply table memory (GuestObjects.alloc table (.bytes (toBytes .unsigned bits))) :=
  invoke_to_be table memory ⟨"i", "b", 0⟩ .unsigned token bits rfl input

theorem i256_to_be_vm (table : Table) (memory : Option MemoryState)
    (token : Word) (bits : Math.Word) (input : readInt256 table .signed token = .ok bits) :
    invoke ⟨"i", "i", 0⟩ #[.i64 token] memory table =
      reply table memory (GuestObjects.alloc table (.bytes (toBytes .signed bits))) :=
  invoke_to_be table memory ⟨"i", "i", 0⟩ .signed token bits rfl input

private theorem piece_vm (field : String) (sign : IntSign) (get : Math.Word → Word)
    (table : Table) (memory : Option MemoryState) (token : Word)
    (dispatch : operation ⟨"i", field, 0⟩ = some (.part sign get)) :
    invoke ⟨"i", field, 0⟩ #[.i64 token] memory table =
      reply table memory ((readInt256Object table sign token).map fun bits => (get bits, table)) :=
  invoke_part table memory ⟨"i", field, 0⟩ sign get token dispatch

theorem u256_hi_hi_vm (table : Table) (memory : Option MemoryState) (token : Word) :
    invoke ⟨"i", "c", 0⟩ #[.i64 token] memory table =
      reply table memory ((readInt256Object table .unsigned token).map fun bits =>
        (UInt64.toBitVec (Int256Codec.obj_to_u256_hi_hi bits), table)) :=
  piece_vm "c" .unsigned (UInt64.toBitVec ∘ Int256Codec.obj_to_u256_hi_hi) table memory token rfl

theorem u256_hi_lo_vm (table : Table) (memory : Option MemoryState) (token : Word) :
    invoke ⟨"i", "d", 0⟩ #[.i64 token] memory table =
      reply table memory ((readInt256Object table .unsigned token).map fun bits =>
        (UInt64.toBitVec (Int256Codec.obj_to_u256_hi_lo bits), table)) :=
  piece_vm "d" .unsigned (UInt64.toBitVec ∘ Int256Codec.obj_to_u256_hi_lo) table memory token rfl

theorem u256_lo_hi_vm (table : Table) (memory : Option MemoryState) (token : Word) :
    invoke ⟨"i", "e", 0⟩ #[.i64 token] memory table =
      reply table memory ((readInt256Object table .unsigned token).map fun bits =>
        (UInt64.toBitVec (Int256Codec.obj_to_u256_lo_hi bits), table)) :=
  piece_vm "e" .unsigned (UInt64.toBitVec ∘ Int256Codec.obj_to_u256_lo_hi) table memory token rfl

theorem u256_lo_lo_vm (table : Table) (memory : Option MemoryState) (token : Word) :
    invoke ⟨"i", "f", 0⟩ #[.i64 token] memory table =
      reply table memory ((readInt256Object table .unsigned token).map fun bits =>
        (UInt64.toBitVec (Int256Codec.obj_to_u256_lo_lo bits), table)) :=
  piece_vm "f" .unsigned (UInt64.toBitVec ∘ Int256Codec.obj_to_u256_lo_lo) table memory token rfl

theorem i256_hi_hi_vm (table : Table) (memory : Option MemoryState) (token : Word) :
    invoke ⟨"i", "j", 0⟩ #[.i64 token] memory table =
      reply table memory ((readInt256Object table .signed token).map fun bits =>
        (Int64.toBitVec (Int256Codec.obj_to_i256_hi_hi bits), table)) :=
  piece_vm "j" .signed (Int64.toBitVec ∘ Int256Codec.obj_to_i256_hi_hi) table memory token rfl

theorem i256_hi_lo_vm (table : Table) (memory : Option MemoryState) (token : Word) :
    invoke ⟨"i", "k", 0⟩ #[.i64 token] memory table =
      reply table memory ((readInt256Object table .signed token).map fun bits =>
        (UInt64.toBitVec (Int256Codec.obj_to_i256_hi_lo bits), table)) :=
  piece_vm "k" .signed (UInt64.toBitVec ∘ Int256Codec.obj_to_i256_hi_lo) table memory token rfl

theorem i256_lo_hi_vm (table : Table) (memory : Option MemoryState) (token : Word) :
    invoke ⟨"i", "l", 0⟩ #[.i64 token] memory table =
      reply table memory ((readInt256Object table .signed token).map fun bits =>
        (UInt64.toBitVec (Int256Codec.obj_to_i256_lo_hi bits), table)) :=
  piece_vm "l" .signed (UInt64.toBitVec ∘ Int256Codec.obj_to_i256_lo_hi) table memory token rfl

theorem i256_lo_lo_vm (table : Table) (memory : Option MemoryState) (token : Word) :
    invoke ⟨"i", "m", 0⟩ #[.i64 token] memory table =
      reply table memory ((readInt256Object table .signed token).map fun bits =>
        (UInt64.toBitVec (Int256Codec.obj_to_i256_lo_lo bits), table)) :=
  piece_vm "m" .signed (UInt64.toBitVec ∘ Int256Codec.obj_to_i256_lo_lo) table memory token rfl

end SorobanLean.Host.GuestInt256
