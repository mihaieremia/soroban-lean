import SorobanLean.Host.ScValDecode

namespace SorobanLean.Host.ContractDataXdr

open ScValEncode (encode writeU32)
open ScValDecode (Error Reader Cursor readU32 takeBytes readValue xdrDepthLimit)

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

/-- The Host creates new entries at sequence zero with a V0 ledger extension.
Core fills in the last-modified sequence when the transaction commits. -/
def freshPersistent (contractId : ByteArray) (key : RuntimeVal) : Envelope :=
  ⟨writeU32 0 ++ persistentHeader contractId key, writeU32 0⟩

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

private def readEntry (durability : Nat) : Reader Entry := do
  let _ ← readU32
  expectWord 6 .unsupportedType
  expectWord 0
  expectWord 1 .unsupportedType
  let contractId ← takeBytes 32
  let key ← readScVal
  expectWord durability .unsupportedType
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
  simp only [freshPersistent, Envelope.withValue, persistentHeader, ByteArray.append_assoc]

end SorobanLean.Host.ContractDataXdr
