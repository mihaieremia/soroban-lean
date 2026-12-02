import SorobanLean.Host.ScValDecode

namespace SorobanLean.Host.ContractDataXdr

open ScValEncode (encode writeBE writeU32)
open ScValDecode (Error Reader Cursor readU32 takeBytes readValue xdrDepthLimit
  ReadsBytes ReadsEncoding reads_pure reads_step reads_u32 reads_exact_bytes)

/-- The envelope of a contract-address LedgerEntry containing contract data. The contract ID is the 32-byte XDR hash. The enclosing ledger extension
is carried as admitted XDR so a value update can preserve it verbatim. -/
structure Envelope where
  leading : ByteArray
  extension : ByteArray

/-- The contract-address row shape used by guest contract data. -/
structure PersistentEntry where
  contractId : ByteArray
  key : RuntimeVal
  value : RuntimeVal
  envelope : Envelope

abbrev Entry := PersistentEntry

private def persistentHeader (contractId : ByteArray) (key : RuntimeVal) : ByteArray :=
  writeU32 6 ++ writeU32 0 ++ writeU32 1 ++ contractId ++ encode key ++ writeU32 1

/-- The LedgerEntry extension variants accepted by the contract-data
decoder. V1 carries an optional Ed25519 sponsor and its V0 extension. -/
inductive LedgerEntryExt where
  | v0
  | v1 (sponsor : Option (BitVec 256))

def LedgerEntryExt.toXdr : LedgerEntryExt → ByteArray
  | .v0 => writeU32 0
  | .v1 none => writeU32 1 ++ writeU32 0 ++ writeU32 0
  | .v1 (some sponsor) =>
    writeU32 1 ++ writeU32 1 ++ writeU32 0 ++ writeBE 32 sponsor.toNat ++ writeU32 0

def persistentEnvelope (lastModified : BitVec 32) (contractId : ByteArray)
    (key : RuntimeVal) (extension : LedgerEntryExt) : Envelope :=
  ⟨writeU32 lastModified.toNat ++ persistentHeader contractId key, extension.toXdr⟩

/-- The Host creates new entries at sequence zero with a V0 ledger extension.
Core fills in the last-modified sequence when the transaction commits. -/
def freshPersistent (contractId : ByteArray) (key : RuntimeVal) : Envelope :=
  persistentEnvelope 0 contractId key .v0

private def expectWord (expected : Nat) (error : Error := .invalidInput) : Reader Unit := do
  if (← readU32) ≠ expected then throw error

private def readLedgerExtension : Reader Unit := do
  match ← readU32 with
  | 0 => pure ()
  | 1 =>
    match ← readU32 with
    | 0 => pure ()
    | 1 =>
      expectWord 0
      let _ ← takeBytes 32
      pure ()
    | _ => throw .invalidInput
    expectWord 0
  | _ => throw .invalidInput

private def readScVal : Reader RuntimeVal := do
  -- LedgerEntry, LedgerEntryData, and ContractDataEntry each take a depth level.
  match ← readValue (xdrDepthLimit - 3) with
  | .ok value => return value
  | .error error => throw error

private def readHeader (durability : Nat) : Reader (ByteArray × RuntimeVal) := do
  let _ ← readU32
  expectWord 6 .unsupportedType
  expectWord 0
  expectWord 1 .unsupportedType
  let contractId ← takeBytes 32
  let key ← readScVal
  expectWord durability .unsupportedType
  return (contractId, key)

private def readEntry (durability : Nat) : Reader Entry := do
  let (contractId, key) ← readHeader durability
  let beforeValue ← get
  let value ← readScVal
  let afterValue ← get
  readLedgerExtension
  let endOfEntry ← get
  return ⟨contractId, key, value, ⟨beforeValue.bytes.extract 0 beforeValue.offset,
    afterValue.bytes.extract afterValue.offset endOfEntry.offset⟩⟩

private def decodeEntry (durability : Nat) (bytes : ByteArray) : Except Error Entry := do
  let (entry, cursor) ← (readEntry durability).run (⟨bytes, 0⟩ : Cursor)
  if cursor.offset = bytes.size then return entry
  else throw .invalidInput

/-- Decode a complete persistent contract-data row independently of the
queried key. Supports the V0 ledger extension and the V1 sponsorship form. -/
def decodePersistent (bytes : ByteArray) : Except Error PersistentEntry :=
  decodeEntry 1 bytes

/-- Decode a complete temporary contract-data row, checking the XDR
durability tag before reading its value. -/
def decodeTemporary (bytes : ByteArray) : Except Error Entry :=
  decodeEntry 0 bytes

/-- The typed instance storage read from a persistent contract-instance
ledger entry. A missing map remains distinct from a present empty map. -/
structure InstanceStorage where
  contractId : ByteArray
  rows : Option (List (RuntimeVal × RuntimeVal))
  /-- Present when the executable directly names a Wasm code entry. -/
  wasmHash : Option ByteArray

private def readContractInstance : Reader InstanceStorage := do
  let _ ← readU32
  expectWord 6 .unsupportedType
  expectWord 0
  expectWord 1 .unsupportedType
  let contractId ← takeBytes 32
  expectWord 20 .unsupportedType
  expectWord 1 .unsupportedType
  let (wasmHash, rows) ← ScValDecode.readContractInstanceStorage (xdrDepthLimit - 3)
  readLedgerExtension
  return ⟨contractId, rows, wasmHash⟩

/-- Validate the complete contract-instance row and keep its XDR storage
order for the Host's instance-map initialization. -/
def decodeContractInstance (bytes : ByteArray) : Except Error InstanceStorage :=
  ScValDecode.readToEnd readContractInstance bytes

/-- Select the decoded envelope only when the stored row carries the
queried canonical contract key. -/
def readPersistentEnvelope (contractId : ByteArray) (key : RuntimeVal) (bytes : ByteArray) :
    Option Envelope := do
  let entry ← (decodePersistent bytes).toOption
  if entry.contractId = contractId ∧ entry.key = key ∧
      entry.envelope.leading.extract 4 entry.envelope.leading.size = persistentHeader contractId key then
    some entry.envelope
  else none

theorem selected_envelope_has_decoded_key
    (selected : readPersistentEnvelope contractId key bytes = some envelope) :
    ∃ entry, decodePersistent bytes = .ok entry ∧
      entry.contractId = contractId ∧ entry.key = key ∧ entry.envelope = envelope := by
  cases decoded : decodePersistent bytes with
  | error error => simp [readPersistentEnvelope, decoded, Except.toOption, Bind.bind, Option.bind] at selected
  | ok entry =>
    simp only [readPersistentEnvelope, decoded, Except.toOption, Bind.bind, Option.bind] at selected
    split at selected
    · rename_i matchesKey
      exact ⟨entry, rfl, matchesKey.1, matchesKey.2.1, Option.some.inj selected⟩
    · contradiction

/-- Existing contract-data writes replace only the value. -/
def Envelope.withValue (envelope : Envelope) (value : RuntimeVal) : ByteArray :=
  envelope.leading ++ encode value ++ envelope.extension

theorem new_persistent_bytes (contractId : ByteArray) (key value : RuntimeVal) :
    (freshPersistent contractId key).withValue value =
      writeU32 0 ++ writeU32 6 ++ writeU32 0 ++ writeU32 1 ++ contractId ++
        encode key ++ writeU32 1 ++ encode value ++ writeU32 0 := by
  simp only [freshPersistent, persistentEnvelope, Envelope.withValue, persistentHeader, LedgerEntryExt.toXdr,
    ByteArray.append_assoc]
  rfl

private theorem reads_expected_word (expected : Nat) (fits : expected < 2 ^ 32) (error : Error) :
    ReadsBytes (expectWord expected error) (writeU32 expected) () := by
  unfold expectWord
  refine reads_step (reads_u32 expected fits) ByteArray.append_empty.symm ?_
  simpa using reads_pure ()

private theorem reads_scval {value : RuntimeVal} (encoded : ReadsEncoding (xdrDepthLimit - 3) value) :
    ReadsBytes readScVal (encode value) value := by
  unfold readScVal
  refine reads_step (reader := readValue (xdrDepthLimit - 3)) encoded ByteArray.append_empty.symm ?_
  exact reads_pure value

private theorem reads_ledger_extension (extension : LedgerEntryExt) :
    ReadsBytes readLedgerExtension extension.toXdr () := by
  unfold readLedgerExtension
  cases extension with
  | v0 =>
    refine reads_step (reads_u32 0 (by decide)) ByteArray.append_empty.symm ?_
    exact reads_pure ()
  | v1 sponsor =>
    cases sponsor with
    | none =>
      simp only [LedgerEntryExt.toXdr, ByteArray.append_assoc]
      refine reads_step (reads_u32 1 (by decide)) rfl ?_
      refine reads_step (reads_u32 0 (by decide)) rfl ?_
      exact reads_expected_word 0 (by decide) .invalidInput
    | some sponsor =>
      simp only [LedgerEntryExt.toXdr, ByteArray.append_assoc]
      refine reads_step (reads_u32 1 (by decide)) rfl ?_
      refine reads_step (reads_u32 1 (by decide)) rfl ?_
      refine reads_step (reads_expected_word 0 (by decide) .invalidInput) rfl ?_
      have read := reads_exact_bytes (writeBE 32 sponsor.toNat)
      rw [ScValEncode.write_be_size] at read
      refine reads_step read rfl ?_
      exact reads_expected_word 0 (by decide) .invalidInput

private theorem reads_persistent_header (lastModified : BitVec 32)
    (idSize : contractId.size = 32) (keyReads : ReadsEncoding (xdrDepthLimit - 3) key)
    (extension : LedgerEntryExt) :
    ReadsBytes (readHeader 1) (persistentEnvelope lastModified contractId key extension).leading
      (contractId, key) := by
  unfold readHeader
  simp only [persistentEnvelope, persistentHeader, ByteArray.append_assoc]
  refine reads_step (reads_u32 lastModified.toNat lastModified.isLt) rfl ?_
  refine reads_step (reads_expected_word 6 (by decide) .unsupportedType) rfl ?_
  refine reads_step (reads_expected_word 0 (by decide) .invalidInput) rfl ?_
  refine reads_step (reads_expected_word 1 (by decide) .unsupportedType) rfl ?_
  have idRead := reads_exact_bytes contractId
  rw [idSize] at idRead
  refine reads_step idRead rfl ?_
  refine reads_step (reads_scval keyReads) rfl ?_
  refine reads_step (reads_expected_word 1 (by decide) .unsupportedType) ByteArray.append_empty.symm ?_
  exact reads_pure (contractId, key)

private theorem then_read {reader : Reader α} {next : α → Reader β}
    (read : reader.run before = .ok (result, reached)) :
    ((reader >>= next).run before) = (next result).run reached := by
  change (reader.run before >>= _) = _
  rw [read]
  rfl

/-- A canonical persistent entry decodes to the same owner, key, value,
last-modified word and ledger extension. These are the bytes retained by
a contract write. -/
theorem decode_persistent_envelope (lastModified : BitVec 32) (extension : LedgerEntryExt)
    (idSize : contractId.size = 32)
    (keyReads : ReadsEncoding (xdrDepthLimit - 3) key)
    (valueReads : ReadsEncoding (xdrDepthLimit - 3) value) :
    let envelope := persistentEnvelope lastModified contractId key extension
    decodePersistent (envelope.withValue value) = .ok ⟨contractId, key, value, envelope⟩ := by
  let envelope := persistentEnvelope lastModified contractId key extension
  let bytes := envelope.withValue value
  let beforeValue := Cursor.mk bytes envelope.leading.size
  let afterValue := Cursor.mk bytes (envelope.leading.size + (encode value).size)
  let endOfEntry := Cursor.mk bytes bytes.size
  have header : (readHeader 1).run ⟨bytes, 0⟩ = .ok ((contractId, key), beforeValue) := by
    simpa [bytes, beforeValue, Envelope.withValue, ByteArray.append_assoc] using
      reads_persistent_header lastModified idSize keyReads extension ByteArray.empty
        (encode value ++ envelope.extension)
  have body : readScVal.run beforeValue = .ok (value, afterValue) :=
    reads_scval valueReads envelope.leading envelope.extension
  have ext : readLedgerExtension.run afterValue = .ok ((), endOfEntry) := by
    have encoding : envelope.extension = extension.toXdr := rfl
    simpa [bytes, Envelope.withValue, afterValue, endOfEntry, encoding, ByteArray.size_append] using
      reads_ledger_extension extension (envelope.leading ++ encode value) ByteArray.empty
  have leading : bytes.extract 0 beforeValue.offset = envelope.leading := by
    change (envelope.leading ++ encode value ++ envelope.extension).extract 0 envelope.leading.size = _
    rw [ByteArray.append_assoc]
    exact ByteArray.extract_append_eq_left rfl
  have extensionBytes : bytes.extract afterValue.offset endOfEntry.offset = envelope.extension := by
    change ((envelope.leading ++ encode value) ++ envelope.extension).extract
      (envelope.leading.size + (encode value).size) _ = _
    apply ByteArray.extract_append_eq_right
    · simp
    · simp [endOfEntry, bytes, Envelope.withValue]
  have decoded : (readEntry 1).run ⟨bytes, 0⟩ = .ok (⟨contractId, key, value, envelope⟩, endOfEntry) := by
    unfold readEntry
    rw [then_read header]
    rw [then_read (next := _) (result := beforeValue) (reached := beforeValue) (by rfl)]
    rw [then_read body]
    rw [then_read (next := _) (result := afterValue) (reached := afterValue) (by rfl)]
    rw [then_read ext]
    rw [then_read (next := _) (result := endOfEntry) (reached := endOfEntry) (by rfl)]
    have same : (⟨bytes.extract 0 beforeValue.offset, bytes.extract afterValue.offset endOfEntry.offset⟩ :
        Envelope) = envelope := by
      rw [leading, extensionBytes]
    change Except.ok ((⟨contractId, key, value,
      ⟨bytes.extract 0 beforeValue.offset, bytes.extract afterValue.offset endOfEntry.offset⟩⟩ : Entry),
      endOfEntry) = _
    rw [same]
  change decodePersistent bytes = _
  simp [decodePersistent, decodeEntry, decoded, endOfEntry, Bind.bind, Except.bind, Pure.pure, Except.pure]
  rfl

/-- Admission's envelope selector accepts the encoding used by the typed
ledger projection. -/
theorem select_persistent_envelope (lastModified : BitVec 32) (extension : LedgerEntryExt)
    (idSize : contractId.size = 32)
    (keyReads : ReadsEncoding (xdrDepthLimit - 3) key)
    (valueReads : ReadsEncoding (xdrDepthLimit - 3) value) :
    let envelope := persistentEnvelope lastModified contractId key extension
    readPersistentEnvelope contractId key (envelope.withValue value) = some envelope := by
  have decoded := decode_persistent_envelope lastModified extension idSize keyReads valueReads
  dsimp only at decoded ⊢
  simp only [readPersistentEnvelope, decoded, Except.toOption, Bind.bind, Option.bind, true_and]
  have header :
      (persistentEnvelope lastModified contractId key extension).leading.extract 4
        (persistentEnvelope lastModified contractId key extension).leading.size = persistentHeader contractId key := by
    unfold persistentEnvelope
    exact ByteArray.extract_append_eq_right (by simp) (by simp)
  rw [header]
  simp

end SorobanLean.Host.ContractDataXdr
