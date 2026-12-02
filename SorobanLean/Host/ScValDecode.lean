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

def requireDepth (remaining needed : Nat) : Reader Unit :=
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

def readAddress (depth : Nat) : Reader (Parsed RuntimeVal) := do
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

private def readContractExecutable (depth : Nat) : Reader (Option ByteArray) := do
  requireDepth depth 3
  match ← readU32 with
  | 0 => return some (← takeBytes 32)
  | 1 => return none
  | 2 =>
    requireDepth depth 2
    let _ ← readAddress (depth - 2)
    let _ ← readOpaque (depth - 2)
    return none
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
        let _ ← readContractExecutable (depth - 1)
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

/-- Read the elements of a required XDR array after its enclosing count. -/
def readValueList (depth count : Nat) : Reader (Parsed (List RuntimeVal)) :=
  readValues depth count (.ok [])

/-- Read the storage and any direct Wasm hash from an XDR
`ScVal::ContractInstance` using the regular ScVal readers. -/
def readContractInstanceStorage : Nat → Reader (Option ByteArray × Option (List (RuntimeVal × RuntimeVal)))
  | 0 => throw .exceededLimit
  | depth + 1 => do
    requireDepth depth 2
    if (← readU32) ≠ 19 then throw .unexpectedType
    requireDepth depth 1
    let wasmHash ← readContractExecutable (depth - 1)
    match ← readOptionalLength (depth - 1) with
    | none => pure (wasmHash, none)
    | some count =>
      match ← readEntries (depth - 4) count (.ok []) with
      | .ok entries => pure (wasmHash, some entries)
      | .error error => throw error

def readToEnd (reader : Reader α) (bytes : ByteArray) : Except Error α := do
  let (value, cursor) ← reader.run ⟨bytes, 0⟩
  if cursor.offset = bytes.size then return value else throw .invalidInput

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

open ScValEncode

/-- The bytes consumed by a successful parser step along one input cursor. -/
structure Consumes (before after : Cursor) (chunk : ByteArray) : Prop where
  sameBuffer : after.bytes = before.bytes
  nextOffset : after.offset = before.offset + chunk.size
  inBounds : after.offset ≤ before.bytes.size
  slice : before.bytes.extract before.offset after.offset = chunk

theorem Consumes.append {before middle after : Cursor} {head tail : ByteArray}
    (first : Consumes before middle head) (rest : Consumes middle after tail) :
    Consumes before after (head ++ tail) := by
  refine ⟨rest.sameBuffer.trans first.sameBuffer, ?_, first.sameBuffer ▸ rest.inBounds, ?_⟩
  · rw [rest.nextOffset, first.nextOffset, ByteArray.size_append, Nat.add_assoc]
  · rw [ByteArray.extract_eq_extract_append_extract middle.offset (by rw [first.nextOffset]; omega)
      (by rw [rest.nextOffset]; omega), first.slice, ← first.sameBuffer, rest.slice]

theorem take_bytes_consumes {count : Nat} {before after : Cursor} {value : ByteArray}
    (ran : (takeBytes count).run before = .ok (value, after)) :
    value.size = count ∧ Consumes before after value := by
  change takeBytes count before = .ok (value, after) at ran
  unfold takeBytes at ran
  split at ran
  · rename_i fits
    cases ran
    have size : (before.bytes.extract before.offset (before.offset + count)).size = count := by
      simp [ByteArray.size_extract, Nat.min_eq_left fits]
    exact ⟨size, rfl, by simp only [size], fits, rfl⟩
  · contradiction

theorem read_be_consumes {width : Nat} {before after : Cursor} {word : Nat}
    (ran : (readBE width).run before = .ok (word, after)) :
    word < 256 ^ width ∧ Consumes before after (writeBE width word) := by
  change ((takeBytes width).run before >>= fun (bytes, next) =>
    Except.ok (Int256Codec.bigEndianNat bytes, next)) = .ok (word, after) at ran
  rcases step : (takeBytes width).run before with failure | ⟨bytes, next⟩
  · rw [step] at ran
    contradiction
  · rw [step] at ran
    cases ran
    obtain ⟨size, consumed⟩ := take_bytes_consumes step
    have restored := write_be_of_bytes bytes
    rw [size] at restored
    rw [restored]
    have bound := Int256Codec.bigEndianNat_lt bytes
    exact ⟨size ▸ bound, consumed⟩

/-- Every successful parse of this value consumes its canonical bytes. -/
def ConsumesEncoding (depth : Nat) (value : RuntimeVal) : Prop :=
  ∀ before after, (readValue depth).run before = .ok (.ok value, after) →
    Consumes before after (encode value)

private theorem successful_step {first : Reader α} {next : α → Reader β}
    {before after : Cursor} {result : β}
    (ran : ((first >>= next).run before) = .ok (result, after)) :
    ∃ value reached, first.run before = .ok (value, reached) ∧ (next value).run reached = .ok (result, after) := by
  change (first.run before >>= fun (value, reached) => (next value).run reached) = _ at ran
  cases stepped : first.run before with
  | error error => simp [stepped, Bind.bind, Except.bind] at ran
  | ok pair =>
    obtain ⟨value, reached⟩ := pair
    exact ⟨value, reached, rfl, by simpa [stepped, Bind.bind, Except.bind] using ran⟩

private theorem depth_read_keeps_cursor {before after : Cursor}
    (ran : (requireDepth depth needed).run before = .ok ((), after)) : before = after := by
  unfold requireDepth at ran
  split at ran
  · exact (Prod.mk.inj (Except.ok.inj ran)).2
  · contradiction

private theorem run_read_step {α β : Type} {first : Reader α} {next : α → Reader β}
    {before after : Cursor} {value : α} (ran : first.run before = .ok (value, after)) :
    ((first >>= next).run before) = (next value).run after := by
  change (first.run before >>= _) = _
  rw [ran]
  rfl

private theorem parsed_address_tag {before after : Cursor} {value : RuntimeVal}
    (ran : (readAddress depth).run before = .ok (.ok value, after)) :
    ValueOrder.typeRank value = 18 := by
  unfold readAddress at ran
  obtain ⟨⟨⟩, middle, _, ran⟩ := successful_step ran
  obtain ⟨tag, start, _, ran⟩ := successful_step ran
  split at ran <;> try contradiction
  all_goals
    repeat first | obtain ⟨_, _, _, ran⟩ := successful_step ran
    try change Except.error _ = _ at ran
    simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
    try contradiction
    rcases ran with ⟨same, _⟩
    first | contradiction | rw [← same]; rfl

private theorem parsed_value_tag {before after : Cursor} {value : RuntimeVal}
    (ran : (readValue (depth + 1)).run before = .ok (.ok value, after)) :
    (requireDepth depth 2).run before = .ok ((), before) ∧
    ∃ payload, readU32.run before = .ok (ValueOrder.typeRank value, payload) := by
  rw [readValue] at ran
  obtain ⟨⟨⟩, checked, depths, ran⟩ := successful_step ran
  have same := depth_read_keeps_cursor depths
  subst checked
  obtain ⟨tag, payload, read, ran⟩ := successful_step ran
  suffices tag = ValueOrder.typeRank value by exact ⟨depths, payload, this ▸ read⟩
  split at ran <;> try contradiction
  all_goals
    first
    | exact (parsed_address_tag ran).symm
    | (
      repeat first | obtain ⟨_, _, _, ran⟩ := successful_step ran
      try change Except.error _ = _ at ran
      simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      try contradiction
      try (rcases ran with ⟨same, _⟩; first | contradiction | rw [← same]; rfl))
  case h_17 =>
    split at ran
    · change Except.ok (Except.error _, _) = _ at ran
      cases ran
    · obtain ⟨parsed, _, _, returned⟩ := successful_step ran
      cases parsed <;> simp [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.map] at returned
      rw [← returned.1]
      rfl
  case h_18 =>
    split at ran
    · change Except.ok (Except.error _, _) = _ at ran
      cases ran
    · obtain ⟨parsed, _, _, returned⟩ := successful_step ran
      cases parsed <;> simp [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.map] at returned
      rw [← returned.1]
      rfl
  case h_20 =>
    split at ran
    · obtain ⟨_, _, _, returned⟩ := successful_step ran
      change Except.ok (Except.error _, _) = _ at returned
      cases returned
    · change Except.ok (Except.error _, _) = _ at ran
      cases ran

private theorem read_optional_length_consumes {before after : Cursor}
    (ran : (readOptionalLength depth).run before = .ok (some count, after)) :
    Consumes before after (writeU32 1 ++ writeU32 count) := by
  unfold readOptionalLength at ran
  obtain ⟨⟨⟩, checked, depths, ran⟩ := successful_step ran
  have same := depth_read_keeps_cursor depths
  subst checked
  obtain ⟨tag, payload, read, ran⟩ := successful_step ran
  split at ran
  · have impossible : Except.ok (none, payload) = Except.ok (some count, after) := ran
    cases impossible
  · obtain ⟨⟨⟩, checked, depths, ran⟩ := successful_step ran
    have same := depth_read_keeps_cursor depths
    subst checked
    obtain ⟨length, reached, body, returned⟩ := successful_step ran
    have parsed : (some length, reached) = (some count, after) := Except.ok.inj returned
    obtain ⟨equal, rfl⟩ := Prod.mk.inj parsed
    cases equal
    exact (read_be_consumes read).2.append (read_be_consumes body).2
  · change Except.error _ = _ at ran
    cases ran

private theorem read_opaque_consumes {before after : Cursor} {bytes : ByteArray}
    (ran : (readOpaque depth maximum).run before = .ok (bytes, after)) :
    Consumes before after (encodeOpaque bytes) := by
  unfold readOpaque at ran
  obtain ⟨⟨⟩, checked, depths, ran⟩ := successful_step ran
  have same := depth_read_keeps_cursor depths
  subst checked
  obtain ⟨count, payload, length, ran⟩ := successful_step ran
  split at ran
  · change Except.error _ = _ at ran
    cases ran
  · obtain ⟨body, padding, bodyRead, ran⟩ := successful_step ran
    obtain ⟨pad, reached, padRead, ran⟩ := successful_step ran
    split at ran
    · rename_i allZero
      have parsed : (body, reached) = (bytes, after) := Except.ok.inj ran
      obtain ⟨rfl, rfl⟩ := parsed
      obtain ⟨bodySize, bodySpan⟩ := take_bytes_consumes bodyRead
      obtain ⟨padSize, padSpan⟩ := take_bytes_consumes padRead
      have zeroBytes : pad = ⟨Array.replicate (paddingLength bytes.size) 0⟩ := by
        apply ByteArray.ext_iff.mpr
        apply Array.ext
        · simpa [ByteArray.size_data, paddingLength, bodySize] using padSize
        · intro i inPad inZero
          simpa using (Array.all_eq_true.mp allZero i inPad)
      simpa only [encodeOpaque, writeU32, ← bodySize, zeroBytes] using
        ((read_be_consumes length).2.append bodySpan).append padSpan
    · change Except.error _ = _ at ran
      cases ran

/-- Successful parsing of a symbol consumes its exact XDR length, contents,
and zero padding. -/
theorem consumes_encoding_symbol (bytes : ByteArray) (depth : Nat) :
    ConsumesEncoding depth (.symbol bytes) := by
  intro before after ran
  cases depth with
  | zero => rw [readValue] at ran; contradiction
  | succ depth =>
    obtain ⟨admitted, payload, tag⟩ := parsed_value_tag ran
    change readU32.run before = .ok (15, payload) at tag
    rw [readValue, run_read_step admitted, run_read_step tag] at ran
    obtain ⟨decoded, reached, body, returned⟩ := successful_step ran
    have same : (Except.ok (RuntimeVal.symbol decoded), reached) = (Except.ok (.symbol bytes), after) :=
      Except.ok.inj returned
    obtain ⟨exactSymbol, rfl⟩ := Prod.mk.inj same
    cases exactSymbol
    rw [encode_symbol]
    exact (read_be_consumes tag).2.append (read_opaque_consumes body)

/-- A fixed-width unsigned ScVal preserves the exact bytes it consumed. -/
theorem consumes_encoding_u32 (bits : BitVec 32) (depth : Nat) :
    ConsumesEncoding depth (.u32 bits) := by
  intro before after ran
  cases depth with
  | zero => rw [readValue] at ran; contradiction
  | succ depth =>
    obtain ⟨admitted, payload, tag⟩ := parsed_value_tag ran
    change readU32.run before = .ok (3, payload) at tag
    rw [readValue, run_read_step admitted, run_read_step tag] at ran
    obtain ⟨word, reached, body, returned⟩ := successful_step ran
    have equal : (Except.ok (RuntimeVal.u32 (BitVec.ofNat 32 word)), reached) =
      (Except.ok (RuntimeVal.u32 bits), after) := Except.ok.inj returned
    obtain ⟨same, rfl⟩ := Prod.mk.inj equal
    cases same
    obtain ⟨fits, span⟩ := read_be_consumes body
    have bitsExact : (BitVec.ofNat 32 word).toNat = word := Nat.mod_eq_of_lt fits
    simpa [encode, appendValue, ValueOrder.typeRank, bitsExact, writeU32] using
      (read_be_consumes tag).2.append span

private theorem contract_address_consumes {before after : Cursor} {bits : BitVec 256}
    (ran : (readAddress depth).run before = .ok (.ok (.contractAddress bits), after)) :
    Consumes before after (writeU32 1 ++ writeBE 32 bits.toNat) := by
  unfold readAddress at ran
  obtain ⟨⟨⟩, checked, depths, ran⟩ := successful_step ran
  have same := depth_read_keeps_cursor depths
  subst checked
  obtain ⟨tag, payload, discriminant, ran⟩ := successful_step ran
  split at ran
  all_goals try solve
    | repeat first | obtain ⟨_, _, _, ran⟩ := successful_step ran
      change Except.error _ = _ at ran
      cases ran
    | repeat first | obtain ⟨_, _, _, ran⟩ := successful_step ran
      simp only [Pure.pure, StateT.pure, StateT.run, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ran
      rcases ran with ⟨_, _⟩
      contradiction
  obtain ⟨⟨⟩, checked, depths, ran⟩ := successful_step ran
  have same := depth_read_keeps_cursor depths
  subst checked
  obtain ⟨word, reached, body, returned⟩ := successful_step ran
  have equal : (Except.ok (RuntimeVal.contractAddress (BitVec.ofNat 256 word)), reached) =
      (Except.ok (RuntimeVal.contractAddress bits), after) := Except.ok.inj returned
  obtain ⟨same, rfl⟩ := Prod.mk.inj equal
  cases same
  obtain ⟨fits, span⟩ := read_be_consumes body
  have bitsExact : (BitVec.ofNat 256 word).toNat = word := Nat.mod_eq_of_lt fits
  rw [bitsExact]
  exact (read_be_consumes discriminant).2.append span

/-- A decoded contract address preserves the discriminants and hash bytes. -/
theorem consumes_encoding_contract_address (bits : BitVec 256) (depth : Nat) :
    ConsumesEncoding depth (.contractAddress bits) := by
  intro before after ran
  cases depth with
  | zero => rw [readValue] at ran; contradiction
  | succ depth =>
    obtain ⟨admitted, payload, tag⟩ := parsed_value_tag ran
    change readU32.run before = .ok (18, payload) at tag
    rw [readValue, run_read_step admitted, run_read_step tag] at ran
    rw [encode_contract_address, ByteArray.append_assoc]
    exact (read_be_consumes tag).2.append (contract_address_consumes ran)

private theorem consumes_empty {cursor : Cursor} (inside : cursor.offset ≤ cursor.bytes.size) :
    Consumes cursor cursor ByteArray.empty :=
  ⟨rfl, by simp, inside, ByteArray.extract_same⟩

private theorem successful_combine {f : α → β → γ} {left : Parsed α} {right : Parsed β} {value : γ}
    (ran : combine f left right = .ok value) :
    ∃ a b, left = .ok a ∧ right = .ok b ∧ f a b = value := by
  cases left with
  | error error =>
    cases right with
    | error other => cases error <;> cases other <;> contradiction
    | ok b => cases error <;> contradiction
  | ok a =>
    cases right with
    | error error => cases error <;> contradiction
    | ok b => exact ⟨a, b, rfl, rfl, Except.ok.inj ran⟩

private theorem read_values_consumes {count depth : Nat} {before after : Cursor}
    {acc : Parsed (List RuntimeVal)} {result : List RuntimeVal}
    (ran : (readValues depth count acc).run before = .ok (.ok result, after)) :
    ∃ prior values, acc = .ok prior ∧ result = prior.reverse ++ values ∧ values.length = count ∧
      ((∀ item ∈ values, ConsumesEncoding depth item) →
        before.offset ≤ before.bytes.size → Consumes before after (appendVector values ByteArray.empty)) := by
  induction count generalizing before acc with
  | zero =>
    rw [readValues] at ran
    cases acc with
    | error error =>
      change Except.ok (Except.error error, before) = _ at ran
      cases ran
    | ok prior =>
      have equal : (Except.ok prior.reverse, before) = (.ok result, after) := Except.ok.inj ran
      obtain ⟨same, rfl⟩ := Prod.mk.inj equal
      refine ⟨prior, [], rfl, by simp [← Except.ok.inj same], rfl, ?_⟩
      intro _ inside
      simpa only [appendVector] using consumes_empty inside
  | succ count ih =>
    rw [readValues] at ran
    obtain ⟨parsed, reached, first, remaining⟩ := successful_step ran
    obtain ⟨priorTail, tail, acceptedTail, resultTail, lengthTail, consumeTail⟩ := ih remaining
    obtain ⟨prior, item, acceptedAcc, acceptedItem, rfl⟩ := successful_combine acceptedTail
    rw [acceptedItem] at first
    refine ⟨prior, item :: tail, acceptedAcc, ?_, by simp [lengthTail], ?_⟩
    · simpa [List.reverse_cons, List.append_assoc] using resultTail
    · intro canonical _
      have head := canonical item (List.mem_cons_self ..) _ _ first
      have tail := consumeTail (fun item member => canonical item (List.mem_cons_of_mem _ member))
        (by simpa only [head.sameBuffer] using head.inBounds)
      rw [appendVector]
      change Consumes before after (appendVector _ (encode item))
      rw [append_vector_spec]
      exact head.append tail

private theorem read_entries_consumes {count depth : Nat} {before after : Cursor}
    {acc : Parsed (List (RuntimeVal × RuntimeVal))} {result : List (RuntimeVal × RuntimeVal)}
    (ran : (readEntries depth count acc).run before = .ok (.ok result, after)) :
    ∃ prior entries, acc = .ok prior ∧ result = prior.reverse ++ entries ∧ entries.length = count ∧
      ((∀ item ∈ entries, ConsumesEncoding (depth - 1) item.1 ∧ ConsumesEncoding (depth - 1) item.2) →
        before.offset ≤ before.bytes.size → Consumes before after (appendMap entries ByteArray.empty)) := by
  induction count generalizing before acc with
  | zero =>
    rw [readEntries] at ran
    cases acc with
    | error error =>
      change Except.ok (Except.error error, before) = _ at ran
      cases ran
    | ok prior =>
      have equal : (Except.ok prior.reverse, before) = (.ok result, after) := Except.ok.inj ran
      obtain ⟨same, rfl⟩ := Prod.mk.inj equal
      refine ⟨prior, [], rfl, by simp [← Except.ok.inj same], rfl, ?_⟩
      intro _ inside
      simpa only [appendMap] using consumes_empty inside
  | succ count ih =>
    cases depth with
    | zero => rw [readEntries] at ran; contradiction
    | succ depth =>
      rw [readEntries] at ran
      obtain ⟨parsedKey, atValue, keyRead, ran⟩ := successful_step ran
      obtain ⟨parsedValue, reached, valueRead, remaining⟩ := successful_step ran
      obtain ⟨priorTail, tail, acceptedTail, resultTail, lengthTail, consumeTail⟩ := ih remaining
      obtain ⟨prior, pair, acceptedAcc, acceptedPair, rfl⟩ := successful_combine acceptedTail
      obtain ⟨key, value, acceptedKey, acceptedValue, rfl⟩ := successful_combine acceptedPair
      rw [acceptedKey] at keyRead
      rw [acceptedValue] at valueRead
      refine ⟨prior, (key, value) :: tail, acceptedAcc, ?_, by simp [lengthTail], ?_⟩
      · simpa [List.reverse_cons, List.append_assoc] using resultTail
      · intro canonical _
        obtain ⟨keyCodec, valueCodec⟩ := canonical (key, value) (List.mem_cons_self ..)
        have keySpan := keyCodec _ _ keyRead
        have valueSpan := valueCodec _ _ valueRead
        have head := keySpan.append valueSpan
        have tail := consumeTail (fun item member => canonical item (List.mem_cons_of_mem _ member))
          (by simpa only [head.sameBuffer] using head.inBounds)
        rw [appendMap]
        change Consumes before after (appendMap _ (appendValue value (encode key)))
        rw [append_value_spec, append_map_spec]
        exact head.append tail

/-- A vector with canonical elements consumes its exact array header and payload. -/
theorem consumes_encoding_vector (items : List RuntimeVal) (depth : Nat)
    (canonical : ∀ item ∈ items, ConsumesEncoding (depth - 3) item) :
    ConsumesEncoding (depth + 1) (.vector items) := by
  intro before after ran
  obtain ⟨admitted, payload, tag⟩ := parsed_value_tag ran
  change readU32.run before = .ok (16, payload) at tag
  rw [readValue, run_read_step admitted, run_read_step tag] at ran
  obtain ⟨length, start, lengthRead, ran⟩ := successful_step ran
  cases length with
  | none => change Except.ok (Except.error _, _) = _ at ran; cases ran
  | some count =>
    obtain ⟨parsed, reached, body, returned⟩ := successful_step ran
    cases parsed with
    | error error => change Except.ok (Except.error _, _) = _ at returned; cases returned
    | ok values =>
      have equal : (Except.ok (RuntimeVal.vector values), reached) = (Except.ok (.vector items), after) :=
        Except.ok.inj returned
      obtain ⟨same, rfl⟩ := Prod.mk.inj equal
      cases same
      obtain ⟨prior, used, initial, result, length, consumed⟩ := read_values_consumes body
      cases initial
      simp only [List.reverse_nil, List.nil_append] at result
      subst used
      have header := (read_be_consumes tag).2.append (read_optional_length_consumes lengthRead)
      have span := consumed canonical (by simpa only [header.sameBuffer] using header.inBounds)
      rw [encode_vector, append_vector_spec, length]
      simpa only [ByteArray.append_assoc, writeU32] using header.append span

/-- A map with canonical entries consumes the same pairs and bytes in input order. -/
theorem consumes_encoding_map (items : List (RuntimeVal × RuntimeVal)) (depth : Nat)
    (canonical : ∀ item ∈ items, ConsumesEncoding (depth - 4) item.1 ∧ ConsumesEncoding (depth - 4) item.2) :
    ConsumesEncoding (depth + 1) (.map items) := by
  intro before after ran
  obtain ⟨admitted, payload, tag⟩ := parsed_value_tag ran
  change readU32.run before = .ok (17, payload) at tag
  rw [readValue, run_read_step admitted, run_read_step tag] at ran
  obtain ⟨length, start, lengthRead, ran⟩ := successful_step ran
  cases length with
  | none => change Except.ok (Except.error _, _) = _ at ran; cases ran
  | some count =>
    obtain ⟨parsed, reached, body, returned⟩ := successful_step ran
    cases parsed with
    | error error => change Except.ok (Except.error _, _) = _ at returned; cases returned
    | ok values =>
      have equal : (Except.ok (RuntimeVal.map values), reached) = (Except.ok (.map items), after) :=
        Except.ok.inj returned
      obtain ⟨same, rfl⟩ := Prod.mk.inj equal
      cases same
      obtain ⟨prior, used, initial, result, length, consumed⟩ := read_entries_consumes body
      cases initial
      simp only [List.reverse_nil, List.nil_append] at result
      subst used
      have header := (read_be_consumes tag).2.append (read_optional_length_consumes lengthRead)
      have span := consumed (by simpa only [Nat.sub_sub] using canonical)
        (by simpa only [header.sameBuffer] using header.inBounds)
      rw [encode_map, append_map_spec, length]
      simpa only [ByteArray.append_assoc, writeU32] using header.append span

def ReadsBytes (reader : Reader α) (encoded : ByteArray) (value : α) : Prop :=
  ∀ before after, reader.run ⟨before ++ encoded ++ after, before.size⟩ =
    .ok (value, ⟨before ++ encoded ++ after, before.size + encoded.size⟩)

theorem read_to_end_of_reads (read : ReadsBytes reader bytes value) :
    readToEnd reader bytes = .ok value := by
  have parsed := read ByteArray.empty ByteArray.empty
  simp [ByteArray.empty_append, ByteArray.append_empty] at parsed
  simp [readToEnd, parsed, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem reads_pure (value : α) : ReadsBytes (pure value) ByteArray.empty value := by
  intro before after
  simp [Pure.pure, StateT.pure, StateT.run, Except.pure]

private theorem reads_bind {reader : Reader α} {next : α → Reader β}
    (first : ReadsBytes reader head value) (tail : ReadsBytes (next value) rest result) :
    ReadsBytes (reader >>= next) (head ++ rest) result := by
  intro before after
  have one := first before (rest ++ after)
  have two := tail (before ++ head) after
  change (reader.run _ >>= _) = _
  simp only [← ByteArray.append_assoc] at one ⊢
  rw [one]
  change (next value).run ⟨before ++ head ++ rest ++ after, before.size + head.size⟩ = _
  simpa [ByteArray.size_append, Nat.add_assoc] using two

theorem reads_step {reader : Reader α} {next : α → Reader β}
    (first : ReadsBytes reader head value) (assembled : encoded = head ++ rest)
    (tail : ReadsBytes (next value) rest result) :
    ReadsBytes (reader >>= next) encoded result :=
  assembled.symm ▸ reads_bind (next := next) first tail

theorem reads_be (width word : Nat) (fits : word < 256 ^ width) :
    ReadsBytes (readBE width) (writeBE width word) word := by
  intro before after
  simpa only [Nat.mod_eq_of_lt fits, write_be_size] using readBE_written before after width word

theorem reads_u32 (word : Nat) (fits : word < 2 ^ 32) :
    ReadsBytes readU32 (writeU32 word) word :=
  reads_be 4 word fits

private theorem reads_depth_check {need depth : Nat} (fits : need ≤ depth) :
    ReadsBytes (requireDepth depth need) ByteArray.empty () := by
  simpa [requireDepth, fits] using reads_pure ()

private theorem reads_after_depth {reader : Reader α} {depth need : Nat}
    (room : need ≤ depth) (rest : ReadsBytes reader encoded result) :
    ReadsBytes (do requireDepth depth need; reader) encoded result :=
  reads_step (next := fun _ => reader) (reads_depth_check room) ByteArray.empty_append.symm rest

theorem reads_map {reader : Reader α} {bytes : ByteArray} {value : α}
    (read : ReadsBytes reader bytes value) (convert : α → β) :
    ReadsBytes (do let observed ← reader; pure (convert observed)) bytes (convert value) := by
  simpa using reads_bind (next := fun observed => pure (convert observed)) read (reads_pure (convert value))

/-- The SDK may place an ScVal inside a larger ledger key. The parser
reads the value at the cursor and leaves the suffix available. -/
def ReadsEncoding (depth : Nat) (value : RuntimeVal) : Prop :=
  ReadsBytes (readValue depth) (encode value) (.ok value)

theorem decode_of_reads_encoding {value : RuntimeVal} (read : ReadsEncoding xdrDepthLimit value) :
    decode (encode value) = .ok value := by
  apply decode_consumed_input _ _ ⟨encode value, (encode value).size⟩
  · simpa [parsePrefix] using read ByteArray.empty ByteArray.empty
  · rfl

theorem reads_encoding_u32 (bits : BitVec 32) {depth : Nat} (fits : 3 ≤ depth) :
    ReadsEncoding depth (.u32 bits) := by
  cases depth with
  | zero => omega
  | succ depth =>
    have encoded : encode (.u32 bits) = writeU32 3 ++ writeU32 bits.toNat := by
      simp [encode, appendValue, ValueOrder.typeRank]
    rw [ReadsEncoding, encoded, readValue]
    apply reads_after_depth (by omega)
    refine reads_step (reads_u32 3 (by decide)) rfl ?_
    simpa using reads_map (β := Parsed RuntimeVal) (reads_u32 bits.toNat bits.isLt)
      (fun n => .ok (.u32 (BitVec.ofNat 32 n)))

theorem decode_u32_word (bits : BitVec 32) :
    decode (encode (.u32 bits)) = .ok (.u32 bits) :=
  decode_of_reads_encoding (reads_encoding_u32 bits (by decide))

theorem reads_exact_bytes (bytes : ByteArray) : ReadsBytes (takeBytes bytes.size) bytes bytes := by
  intro before after
  rw [takeBytes_slice _ _ (by simp)]
  rw [show before.size + bytes.size = (before ++ bytes).size by simp]
  rw [ByteArray.extract_append_size_left, ByteArray.extract_append_eq_right rfl (by simp)]

theorem reads_opaque {depth maximum : Nat} (bytes : ByteArray)
    (room : 3 ≤ depth) (length : bytes.size < 2 ^ 32) (bounded : bytes.size ≤ maximum) :
    ReadsBytes (readOpaque depth maximum) (encodeOpaque bytes) bytes := by
  let padding : ByteArray := ⟨Array.replicate (paddingLength bytes.size) 0⟩
  have paddingSize : padding.size = paddingLength bytes.size := by
    change (Array.replicate (paddingLength bytes.size) (0 : UInt8)).size = _
    rw [Array.size_replicate]
  have zeros : padding.data.all (· == 0) = true := by
    change (Array.replicate (paddingLength bytes.size) (0 : UInt8)).all (· == 0) = true
    rw [Array.all_replicate]
    split <;> rfl
  have pad := reads_exact_bytes padding
  rw [paddingSize] at pad
  unfold readOpaque encodeOpaque
  apply reads_after_depth room
  rw [ByteArray.append_assoc]
  refine reads_step (reads_u32 bytes.size length) rfl ?_
  simp only [Nat.not_lt_of_ge bounded, ↓reduceIte]
  refine reads_step (reads_exact_bytes bytes) rfl ?_
  refine reads_step pad ByteArray.append_empty.symm ?_
  simpa only [zeros, ↓reduceIte] using reads_pure bytes

theorem reads_encoding_symbol (bytes : ByteArray) {depth : Nat}
    (room : 4 ≤ depth) (bounded : bytes.size ≤ 32) : ReadsEncoding depth (.symbol bytes) := by
  cases depth with
  | zero => omega
  | succ depth =>
    rw [ReadsEncoding, encode_symbol, readValue]
    apply reads_after_depth (by omega)
    refine reads_step (reads_u32 15 (by decide)) rfl ?_
    exact reads_map (β := Parsed RuntimeVal)
      (reads_opaque bytes (depth := depth) (maximum := 32) (by omega) (by omega) bounded)
      (fun bytes => .ok (.symbol bytes))

theorem reads_encoding_u64 (bits : BitVec 64) {depth : Nat} (fits : 3 ≤ depth) :
    ReadsEncoding depth (.u64 bits) := by
  cases depth with
  | zero => omega
  | succ depth =>
    have encoded : encode (.u64 bits) = writeU32 5 ++ writeBE 8 bits.toNat := by
      simp [encode, appendValue, ValueOrder.typeRank]
    rw [ReadsEncoding, encoded, readValue]
    apply reads_after_depth (by omega)
    refine reads_step (reads_u32 5 (by decide)) rfl ?_
    simpa using reads_map (β := Parsed RuntimeVal) (reads_be 8 bits.toNat bits.isLt)
      (fun n => .ok (.u64 (BitVec.ofNat 64 n)))

theorem reads_encoding_bool (value : Bool) {depth : Nat} (fits : 3 ≤ depth) :
    ReadsEncoding depth (.bool value) := by
  cases depth with
  | zero => omega
  | succ depth =>
    have encoded : encode (.bool value) = writeU32 0 ++ writeU32 (if value then 1 else 0) := by
      simp [encode, appendValue, ValueOrder.typeRank]
    rw [ReadsEncoding, encoded, readValue]
    apply reads_after_depth (by omega)
    refine reads_step (reads_u32 0 (by decide)) rfl ?_
    have bound : (if value then 1 else 0 : Nat) < 2 ^ 32 := by cases value <;> decide
    cases value <;> exact reads_map (β := Parsed RuntimeVal) (reads_u32 _ bound) (fun n => .ok (.bool (n == 1)))

theorem reads_encoding_int128 (sign : IntSign) (bits : BitVec 128) {depth : Nat} (fits : 3 ≤ depth) :
    ReadsEncoding depth (.int128 sign bits) := by
  cases depth with
  | zero => omega
  | succ depth =>
    have encoded : encode (.int128 sign bits) =
        writeU32 (if sign = .signed then 10 else 9) ++ writeBE 16 bits.toNat := by
      cases sign <;> simp [encode, appendValue, ValueOrder.typeRank]
    rw [ReadsEncoding, encoded, readValue]
    apply reads_after_depth (by omega)
    cases sign
    · refine reads_step (reads_u32 9 (by decide)) rfl ?_
      simpa using reads_map (β := Parsed RuntimeVal) (reads_be 16 bits.toNat bits.isLt)
        (fun n => .ok (.int128 .unsigned (BitVec.ofNat 128 n)))
    · refine reads_step (reads_u32 10 (by decide)) rfl ?_
      simpa using reads_map (β := Parsed RuntimeVal) (reads_be 16 bits.toNat bits.isLt)
        (fun n => .ok (.int128 .signed (BitVec.ofNat 128 n)))

private theorem reads_zero : ReadsBytes (readZero 1) (writeU32 0) () := by
  unfold readZero
  apply reads_after_depth (by decide)
  refine reads_step (reads_u32 0 (by decide)) ByteArray.append_empty.symm ?_
  simpa using reads_pure ()

theorem reads_encoding_contract_address (bits : BitVec 256) {depth : Nat} (fits : 5 ≤ depth) :
    ReadsEncoding depth (.contractAddress bits) := by
  cases depth with
  | zero => omega
  | succ depth =>
    rw [ReadsEncoding, encode_contract_address, readValue, ByteArray.append_assoc]
    apply reads_after_depth (by omega)
    refine reads_step (reads_u32 18 (by decide)) rfl ?_
    unfold readAddress
    apply reads_after_depth (by omega)
    refine reads_step (reads_u32 1 (by decide)) rfl ?_
    apply reads_after_depth (by omega)
    simpa using reads_map (β := Parsed RuntimeVal) (reads_be 32 bits.toNat bits.isLt)
      (fun n => .ok (.contractAddress (BitVec.ofNat 256 n)))

theorem reads_encoding_account_address (bits : BitVec 256) {depth : Nat} (fits : 6 ≤ depth) :
    ReadsEncoding depth (.address bits) := by
  cases depth with
  | zero => omega
  | succ depth =>
    rw [ReadsEncoding, encode_account, readValue]
    simp only [ByteArray.append_assoc]
    apply reads_after_depth (by omega)
    refine reads_step (reads_u32 18 (by decide)) rfl ?_
    unfold readAddress
    apply reads_after_depth (by omega)
    refine reads_step (reads_u32 0 (by decide)) rfl ?_
    apply reads_after_depth (by omega)
    refine reads_step reads_zero rfl ?_
    simpa using reads_map (β := Parsed RuntimeVal) (reads_be 32 bits.toNat bits.isLt)
      (fun n => .ok (.address (BitVec.ofNat 256 n)))


private theorem reads_optional_length {depth length : Nat}
    (room : 4 ≤ depth) (fits : length < 2 ^ 32) :
    ReadsBytes (readOptionalLength depth) (writeU32 1 ++ writeU32 length) (some length) := by
  unfold readOptionalLength
  apply reads_after_depth (by omega)
  refine reads_step (reads_u32 1 (by decide)) rfl ?_
  apply reads_after_depth room
  exact reads_map (reads_u32 length fits) some

private theorem reads_encoded_values {depth : Nat} (items : List RuntimeVal)
    (all : ∀ value ∈ items, ReadsEncoding depth value) (acc : List RuntimeVal) :
    ReadsBytes (readValues depth items.length (.ok acc)) (appendVector items ByteArray.empty)
      (.ok (acc.reverse ++ items)) := by
  induction items generalizing acc with
  | nil => simpa [appendVector, readValues, Except.map] using reads_pure (Except.ok (ε := Error) acc.reverse)
  | cons item rest ih =>
    simp only [List.length_cons, appendVector]
    rw [readValues, append_value_spec item ByteArray.empty, ByteArray.empty_append, append_vector_spec]
    have head := all item (by simp)
    have tail := ih (fun value member => all value (List.mem_cons_of_mem _ member)) (item :: acc)
    refine reads_step head rfl ?_
    simpa [combine, List.reverse_cons, List.append_assoc] using tail

theorem reads_encoded_value_list {depth : Nat} (items : List RuntimeVal)
    (all : ∀ value ∈ items, ReadsEncoding depth value) :
    ReadsBytes (readValueList depth items.length) (appendVector items ByteArray.empty)
      (.ok items) := by
  simpa [readValueList] using reads_encoded_values items all []

private theorem reads_encoded_map_entries {depth : Nat} (entries : List (RuntimeVal × RuntimeVal))
    (all : ∀ row ∈ entries, ReadsEncoding depth row.1 ∧ ReadsEncoding depth row.2)
    (acc : List (RuntimeVal × RuntimeVal)) :
    ReadsBytes (readEntries (depth + 1) entries.length (.ok acc)) (appendMap entries ByteArray.empty)
      (.ok (acc.reverse ++ entries)) := by
  induction entries generalizing acc with
  | nil => simpa [appendMap, readEntries, Except.map] using reads_pure (Except.ok (ε := Error) acc.reverse)
  | cons row rest ih =>
    rcases row with ⟨key, value⟩
    simp only [List.length_cons, appendMap]
    rw [readEntries, append_value_spec key ByteArray.empty, ByteArray.empty_append, append_value_spec, append_map_spec]
    obtain ⟨readKey, readValue⟩ := all (key, value) (by simp)
    have tail := ih (fun row member => all row (List.mem_cons_of_mem _ member)) ((key, value) :: acc)
    simp only [ByteArray.append_assoc]
    refine reads_step readKey rfl ?_
    refine reads_step readValue rfl ?_
    simpa [combine, List.reverse_cons, List.append_assoc] using tail

/-- Vector lengths use an unsigned XDR word. Each element is read at the
same remaining depth, and the original element order is retained. -/
theorem reads_encoding_vector (items : List RuntimeVal) {depth : Nat}
    (room : 4 ≤ depth) (fits : items.length < 2 ^ 32)
    (all : ∀ item ∈ items, ReadsEncoding (depth - 3) item) :
    ReadsEncoding (depth + 1) (.vector items) := by
  rw [ReadsEncoding, encode_vector, append_vector_spec, readValue]
  have payload := reads_encoded_values items all []
  simp only [List.reverse_nil, List.nil_append] at payload
  apply reads_after_depth (by omega)
  refine reads_step (rest := (writeU32 1 ++ writeU32 items.length) ++ appendVector items ByteArray.empty)
    (reads_u32 16 (by decide)) (by simp only [ByteArray.append_assoc]) ?_
  refine reads_step (reads_optional_length room fits) rfl ?_
  exact reads_map payload (fun values => values.map RuntimeVal.vector)

/-- XDR map entries spend one level on the entry wrapper. Each key and
value is then read at the same depth, in the encoded order. -/
theorem reads_encoding_map (entries : List (RuntimeVal × RuntimeVal)) {depth : Nat}
    (room : 4 ≤ depth) (fits : entries.length < 2 ^ 32)
    (all : ∀ row ∈ entries, ReadsEncoding (depth - 4) row.1 ∧ ReadsEncoding (depth - 4) row.2) :
    ReadsEncoding (depth + 1) (.map entries) := by
  rw [ReadsEncoding, encode_map, append_map_spec, readValue]
  have payload := reads_encoded_map_entries entries all []
  simp only [List.reverse_nil, List.nil_append] at payload
  have framed : depth - 4 + 1 = depth - 3 := by omega
  rw [framed] at payload
  apply reads_after_depth (by omega)
  refine reads_step (rest := (writeU32 1 ++ writeU32 entries.length) ++ appendMap entries ByteArray.empty)
    (reads_u32 17 (by decide)) (by simp only [ByteArray.append_assoc]) ?_
  refine reads_step (reads_optional_length room fits) rfl ?_
  exact reads_map payload (fun values => values.map RuntimeVal.map)

end SorobanLean.Host.ScValDecode
