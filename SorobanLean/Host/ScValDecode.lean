import SorobanLean.Host.Int256Codec
import SorobanLean.Host.ScValEncode
import SorobanLean.Host.RuntimeVal

namespace SorobanLean.Host.ScValDecode

inductive Error where
  | invalidInput
  | exceededLimit
  | unexpectedType
  | unexpectedAddressType
  | unsupportedType
  deriving DecidableEq, Repr

/-- A cursor reports where the next XDR field starts. Each successful read
advances monotonically, while a failed read discards the cursor. -/
structure Cursor where
  bytes : ByteArray
  offset : Nat

abbrev Reader (α : Type) := StateT Cursor (Except Error) α

/-- Use the supplied buffer size as the XDR length limit, as the native host
does. Missing bytes therefore fail at the limit check. -/
def takeBytes (count : Nat) : Reader ByteArray := fun cursor =>
  if cursor.offset + count ≤ cursor.bytes.size then
    .ok (cursor.bytes.extract cursor.offset (cursor.offset + count),
      { cursor with offset := cursor.offset + count })
  else .error .exceededLimit

def readBE (count : Nat) : Reader Nat :=
  (takeBytes count).map Int256Codec.bigEndianNat

def readU32 : Reader Nat := readBE 4

private def requireDepth (remaining needed : Nat) : Reader Unit :=
  if needed ≤ remaining then pure () else throw .exceededLimit

/-- Read a variable opaque object with a length prefix and zero padding.
Soroban strings carry raw bytes independently of UTF-8. -/
def readOpaque (depth : Nat) (maximum : Nat := 2^32 - 1) : Reader ByteArray := do
  requireDepth depth 3
  let count ← readU32
  if maximum < count then throw .invalidInput
  let padding := (4 - count % 4) % 4
  let payload ← takeBytes count
  let pad ← takeBytes padding
  if pad.data.all (· == 0) then return payload
  else throw .invalidInput

private def readOptionalLength (depth : Nat) : Reader (Option Nat) := do
  requireDepth depth 2
  match ← readU32 with
  | 0 => return none
  | 1 =>
    -- Option, ScVec/ScMap, VecM, then the count's primitive reader.
    requireDepth depth 4
    return some (← readU32)
  | _ => throw .invalidInput

private def readZero (depth : Nat) : Reader Unit := do
  requireDepth depth 1
  unless (← readU32) == 0 do throw .invalidInput

/-- Parsing and guest representability are separate. The parser still checks
the complete input if a structurally valid arm cannot be converted to Val. -/
abbrev Parsed (α : Type) := Except Error α

private def combine (f : α → β → γ) (left : Parsed α) (right : Parsed β) : Parsed γ :=
  match left, right with
  | .error .unexpectedType, _ | _, .error .unexpectedType => .error .unexpectedType
  | .error err, _ | _, .error err => .error err
  | .ok x, .ok y => .ok (f x y)

private def readAddress (depth : Nat) : Reader (Parsed RuntimeVal) := do
  requireDepth depth 3
  match ← readU32 with
  | 0 =>
    requireDepth depth 5
    readZero 1
    return .ok (.address (BitVec.ofNat 256 (← readBE 32)))
  | 1 =>
    requireDepth depth 4
    return .ok (.contractAddress (BitVec.ofNat 256 (← readBE 32)))
  | 2 =>
    let id ← readBE 8
    requireDepth depth 4
    let key ← readBE 32
    return .ok (.muxedAccount (BitVec.ofNat 256 key) (BitVec.ofNat 64 id))
  | 3 =>
    requireDepth depth 4
    readZero 1
    let _ ← takeBytes 32
    return .error .unexpectedAddressType
  | 4 =>
    requireDepth depth 4
    let _ ← takeBytes 32
    return .error .unexpectedAddressType
  | 5 =>
    let id ← readBE 8
    requireDepth depth 5
    let hash ← readBE 32
    return .ok (.muxedContract (BitVec.ofNat 256 hash) (BitVec.ofNat 64 id))
  | _ => throw .invalidInput

private def readContractExecutable (depth : Nat) : Reader Unit := do
  requireDepth depth 3
  match ← readU32 with
  | 0 =>
    let _ ← takeBytes 32
    return ()
  | 1 => return ()
  | 2 =>
    requireDepth depth 2
    let _ ← readAddress (depth - 2)
    let _ ← readOpaque (depth - 2)
    return ()
  | _ => throw .invalidInput

private def readScError (depth : Nat) : Reader ScError := do
  requireDepth depth 3
  let kind ← readU32
  if 10 ≤ kind then throw .invalidInput
  let code ← readU32
  if kind ≠ 0 && 10 ≤ code then throw .invalidInput
  return ⟨UInt32.ofNat kind, UInt32.ofNat code⟩

mutual
  /-- The depth counter accounts for generated XDR wrappers and primitive
  reads, including the extra entry wrapper around every map pair. -/
  def readValue : Nat → Reader (Parsed RuntimeVal)
    | 0 => throw .exceededLimit
    | depth + 1 => do
      requireDepth depth 2
      match ← readU32 with
      | 0 =>
        -- The pinned stellar-xdr boolean reader tests equality with 1.
        return .ok (.bool ((← readU32) == 1))
      | 1 => return .ok .void
      | 2 => return .ok (.error (← readScError depth))
      | 3 => return .ok (.u32 (BitVec.ofNat 32 (← readU32)))
      | 4 => return .ok (.i32 (BitVec.ofNat 32 (← readU32)))
      | 5 => return .ok (.u64 (BitVec.ofNat 64 (← readBE 8)))
      | 6 => return .ok (.i64 (BitVec.ofNat 64 (← readBE 8)))
      | 7 => return .ok (.timepoint (BitVec.ofNat 64 (← readBE 8)))
      | 8 => return .ok (.duration (BitVec.ofNat 64 (← readBE 8)))
      | 9 => return .ok (.int128 .unsigned (BitVec.ofNat 128 (← readBE 16)))
      | 10 => return .ok (.int128 .signed (BitVec.ofNat 128 (← readBE 16)))
      | 11 => return .ok (.int256 .unsigned (BitVec.ofNat 256 (← readBE 32)))
      | 12 => return .ok (.int256 .signed (BitVec.ofNat 256 (← readBE 32)))
      | 13 => return .ok (.bytes (← readOpaque depth))
      | 14 => return .ok (.string (← readOpaque depth))
      | 15 => return .ok (.symbol (← readOpaque depth 32))
      | 16 =>
        match ← readOptionalLength depth with
        | none => return .error .unexpectedType
        | some count =>
          return (← readValues (depth - 3) count (.ok [])).map .vector
      | 17 =>
        match ← readOptionalLength depth with
        | none => return .error .unexpectedType
        | some count =>
          return (← readEntries (depth - 3) count (.ok [])).map .map
      | 18 => readAddress depth
      | 19 =>
        requireDepth depth 1
        readContractExecutable (depth - 1)
        if let some count ← readOptionalLength (depth - 1) then
          let _ ← readEntries (depth - 4) count (.ok [])
          pure ()
        return .error .unexpectedType
      | 20 => return .error .unexpectedType
      | 21 =>
        let _ ← readBE 8
        return .error .unexpectedType
      | 22 => return .ok (.executableTag (← readOpaque depth))
      | _ => throw .invalidInput
  termination_by depth => (depth, 0)
  decreasing_by all_goals (apply Prod.Lex.left; omega)

  private def readValues (depth : Nat) : Nat → Parsed (List RuntimeVal) →
      Reader (Parsed (List RuntimeVal))
    | 0, acc => return acc.map List.reverse
    | remaining + 1, acc => do
      let value ← readValue depth
      readValues depth remaining (combine (fun values item => item :: values) acc value)
  termination_by count _ => (depth, count + 1)
  decreasing_by all_goals (apply Prod.Lex.right; omega)

  private def readEntries : Nat → Nat → Parsed (List (RuntimeVal × RuntimeVal)) →
      Reader (Parsed (List (RuntimeVal × RuntimeVal)))
    | _, 0, acc => return acc.map List.reverse
    | 0, _ + 1, _ => throw .exceededLimit
    | depth + 1, remaining + 1, acc => do
      let key ← readValue depth
      let value ← readValue depth
      readEntries (depth + 1) remaining (combine (fun entries pair => pair :: entries) acc
        (combine Prod.mk key value))
  termination_by depth count _ => (depth, count + 1)
  decreasing_by
    all_goals first | (apply Prod.Lex.left; omega) | (apply Prod.Lex.right; omega)
end

def xdrDepthLimit : Nat := 500

def parsePrefix (bytes : ByteArray) : Except Error (Parsed RuntimeVal × Cursor) :=
  (readValue xdrDepthLimit).run ⟨bytes, 0⟩

def decode (bytes : ByteArray) : Except Error RuntimeVal :=
  match parsePrefix bytes with
  | .error err => .error err
  | .ok (result, cursor) => if cursor.offset = bytes.size then result else .error .invalidInput

theorem takeBytes_past_limit (cursor : Cursor) (count : Nat)
    (short : cursor.bytes.size < cursor.offset + count) :
    (takeBytes count).run cursor = .error .exceededLimit := by
  simp [takeBytes, StateT.run, Nat.not_le_of_lt short]

theorem takeBytes_slice (cursor : Cursor) (count : Nat)
    (available : cursor.offset + count ≤ cursor.bytes.size) :
    (takeBytes count).run cursor =
      .ok (cursor.bytes.extract cursor.offset (cursor.offset + count),
        { cursor with offset := cursor.offset + count }) := by
  simp [takeBytes, StateT.run, available]

theorem readBE_slice (cursor : Cursor) (count : Nat)
    (available : cursor.offset + count ≤ cursor.bytes.size) :
    (readBE count).run cursor =
      .ok (Int256Codec.bigEndianNat (cursor.bytes.extract cursor.offset (cursor.offset + count)),
        { cursor with offset := cursor.offset + count }) := by
  simp [readBE, StateT.run, StateT.map, takeBytes, available,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem readOpaque_slice (cursor afterLength : Cursor) (depth maximum count : Nat)
    (depthFits : 3 ≤ depth) (countFits : count ≤ maximum)
    (lengthRead : readU32.run cursor = .ok (count, afterLength))
    (bytesFit : afterLength.offset + count + (4 - count % 4) % 4 ≤ afterLength.bytes.size) :
    let endOfPayload := afterLength.offset + count
    let endOfPadding := endOfPayload + (4 - count % 4) % 4
    (readOpaque depth maximum).run cursor =
      if (afterLength.bytes.extract endOfPayload endOfPadding).data.all (· == 0) then
        .ok (afterLength.bytes.extract afterLength.offset endOfPayload,
          { afterLength with offset := endOfPadding })
      else .error .invalidInput := by
  change readU32 cursor = .ok (count, afterLength) at lengthRead
  have bodyFits : afterLength.offset + count ≤ afterLength.bytes.size := by omega
  simp [readOpaque, requireDepth, depthFits, StateT.run, StateT.bind, StateT.pure, lengthRead,
    Nat.not_lt.mpr countFits, takeBytes, bodyFits, bytesFit, Bind.bind, Except.bind,
    Pure.pure, Except.pure]
  split <;> rfl

theorem readBoolean_payload (depth : Nat) (cursor payload next : Cursor) (word : Nat)
    (depthFits : 2 ≤ depth)
    (tag : readU32.run cursor = .ok (0, payload))
    (body : readU32.run payload = .ok (word, next)) :
    (readValue (depth + 1)).run cursor =
      .ok (.ok (.bool (word == 1)), next) := by
  change readU32 cursor = .ok (0, payload) at tag
  change readU32 payload = .ok (word, next) at body
  rw [readValue]
  simp [requireDepth, depthFits, StateT.run, StateT.bind, StateT.pure, tag, body,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem readExecutableTag_payload (depth : Nat) (cursor payload next : Cursor)
    (bytes : ByteArray) (depthFits : 3 ≤ depth)
    (tagRead : readU32.run cursor = .ok (22, payload))
    (bodyRead : (readOpaque depth).run payload = .ok (bytes, next)) :
    (readValue (depth + 1)).run cursor = .ok (.ok (.executableTag bytes), next) := by
  change readU32 cursor = .ok (22, payload) at tagRead
  change readOpaque depth (2^32 - 1) payload = .ok (bytes, next) at bodyRead
  have tagDepth : 2 ≤ depth := by omega
  rw [readValue]
  simp [requireDepth, tagDepth, StateT.run, StateT.bind, StateT.pure, tagRead, bodyRead,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem readMuxedAccount_payload (depth : Nat) (cursor address idField keyField next : Cursor)
    (id key : Nat) (depthFits : 4 ≤ depth)
    (tagRead : readU32.run cursor = .ok (18, address))
    (addressRead : readU32.run address = .ok (2, idField))
    (idRead : (readBE 8).run idField = .ok (id, keyField))
    (keyRead : (readBE 32).run keyField = .ok (key, next)) :
    (readValue (depth + 1)).run cursor =
      .ok (.ok (.muxedAccount (BitVec.ofNat 256 key) (BitVec.ofNat 64 id)), next) := by
  change readU32 cursor = .ok (18, address) at tagRead
  change readU32 address = .ok (2, idField) at addressRead
  change readBE 8 idField = .ok (id, keyField) at idRead
  change readBE 32 keyField = .ok (key, next) at keyRead
  have valueDepth : 2 ≤ depth := by omega
  have addressDepth : 3 ≤ depth := by omega
  rw [readValue]
  simp [readAddress, requireDepth, valueDepth, addressDepth, depthFits, StateT.run, StateT.bind,
    StateT.pure, tagRead, addressRead, idRead, keyRead, Bind.bind, Except.bind, Pure.pure,
    Except.pure]

theorem readMuxedContract_payload (depth : Nat) (cursor address idField hashField next : Cursor)
    (id hash : Nat) (depthFits : 5 ≤ depth)
    (tagRead : readU32.run cursor = .ok (18, address))
    (addressRead : readU32.run address = .ok (5, idField))
    (idRead : (readBE 8).run idField = .ok (id, hashField))
    (hashRead : (readBE 32).run hashField = .ok (hash, next)) :
    (readValue (depth + 1)).run cursor =
      .ok (.ok (.muxedContract (BitVec.ofNat 256 hash) (BitVec.ofNat 64 id)), next) := by
  change readU32 cursor = .ok (18, address) at tagRead
  change readU32 address = .ok (5, idField) at addressRead
  change readBE 8 idField = .ok (id, hashField) at idRead
  change readBE 32 hashField = .ok (hash, next) at hashRead
  have valueDepth : 2 ≤ depth := by omega
  have addressDepth : 3 ≤ depth := by omega
  rw [readValue]
  simp [readAddress, requireDepth, valueDepth, addressDepth, depthFits, StateT.run, StateT.bind,
    StateT.pure, tagRead, addressRead, idRead, hashRead, Bind.bind, Except.bind, Pure.pure,
    Except.pure]

theorem decode_trailing_input (bytes : ByteArray) (result : Parsed RuntimeVal) (cursor : Cursor)
    (parsed : parsePrefix bytes = .ok (result, cursor)) (trailing : cursor.offset ≠ bytes.size) :
    decode bytes = .error .invalidInput := by
  simp [decode, parsed, trailing]

theorem decode_consumed_input (bytes : ByteArray) (result : Parsed RuntimeVal) (cursor : Cursor)
    (parsed : parsePrefix bytes = .ok (result, cursor)) (consumed : cursor.offset = bytes.size) :
    decode bytes = result := by
  simp [decode, parsed, consumed]

theorem readBE_written (before after : ByteArray) (width value : Nat) :
    let bytes := before ++ ScValEncode.writeBE width value ++ after
    (readBE width).run ⟨bytes, before.size⟩ =
      .ok (value % 256^width, ⟨bytes, before.size + width⟩) := by
  dsimp only
  rw [readBE_slice _ _ (by simp)]
  rw [show before.size + width = (before ++ ScValEncode.writeBE width value).size by simp]
  rw [ByteArray.extract_append_size_left, ByteArray.extract_append_eq_right rfl ByteArray.size_append,
    ScValEncode.write_be_nat]

theorem decode_u32_word (bits : BitVec 32) :
    decode (ScValEncode.encode (.u32 bits)) = .ok (.u32 bits) := by
  have encoded : ScValEncode.encode (.u32 bits) =
      ScValEncode.writeU32 3 ++ ScValEncode.writeU32 bits.toNat := by
    simp [ScValEncode.encode, ScValEncode.appendValue, ValueOrder.typeRank]
  rw [encoded]
  let bytes := ScValEncode.writeU32 3 ++ ScValEncode.writeU32 bits.toNat
  change decode bytes = .ok (.u32 bits)
  have tagRead : readU32 ⟨bytes, 0⟩ = .ok (3, ⟨bytes, 4⟩) := by
    simpa [bytes, readU32, StateT.run, ScValEncode.writeU32] using
      (readBE_written ByteArray.empty (ScValEncode.writeU32 bits.toNat) 4 3)
  have bodyRead : readU32 ⟨bytes, 4⟩ = .ok (bits.toNat, ⟨bytes, 8⟩) := by
    simpa [bytes, readU32, StateT.run, ScValEncode.writeU32, Nat.mod_eq_of_lt bits.isLt]
      using (readBE_written (ScValEncode.writeU32 3) ByteArray.empty 4 bits.toNat)
  have parsed : parsePrefix bytes = .ok (.ok (.u32 bits), ⟨bytes, 8⟩) := by
    unfold parsePrefix xdrDepthLimit
    change (readValue (499 + 1)).run ⟨bytes, 0⟩ = _
    rw [readValue]
    simp [StateT.run, requireDepth, StateT.bind, StateT.pure, tagRead, bodyRead,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  exact decode_consumed_input bytes _ _ parsed (by simp [bytes])

end SorobanLean.Host.ScValDecode
