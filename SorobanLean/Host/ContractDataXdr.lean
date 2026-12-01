import SorobanLean.Host.ScValDecode

namespace SorobanLean.Host.ContractDataXdr

open ScValEncode (encode writeU32)

/-- The envelope of a contract-address LedgerEntry containing persistent contract
data. The contract ID is the 32-byte XDR hash. The enclosing ledger extension
is carried as admitted XDR so a value update can preserve it verbatim. -/
structure Envelope where
  leading : ByteArray
  extension : ByteArray

private def persistentHeader (contractId : ByteArray) (key : RuntimeVal) : ByteArray :=
  writeU32 6 ++ writeU32 0 ++ writeU32 1 ++ contractId ++ encode key ++ writeU32 1

/-- The Host creates new entries at sequence zero with a V0 ledger extension.
Core fills in the last-modified sequence when the transaction commits. -/
def freshPersistent (contractId : ByteArray) (key : RuntimeVal) : Envelope :=
  ⟨writeU32 0 ++ persistentHeader contractId key, writeU32 0⟩

/-- Preserve the admitted envelope around the value of an existing row.
The enclosing ledger extension is already validated at ledger admission. -/
def readPersistentEnvelope (contractId : ByteArray) (key : RuntimeVal) (bytes : ByteArray) :
    Option Envelope := do
  let header := persistentHeader contractId key
  let valueStart := 4 + header.size
  if contractId.size != 32 || bytes.extract 4 valueStart != header then none
  else
    let tail := bytes.extract valueStart bytes.size
    match ScValDecode.parsePrefix tail with
    | .error _ | .ok (.error _, _) => none
    | .ok (.ok _, afterValue) =>
      let suffix := tail.extract afterValue.offset tail.size
      if suffix.size < 4 then none
      else some ⟨bytes.extract 0 valueStart, suffix⟩

/-- Existing contract-data writes replace only the value. -/
def Envelope.withValue (envelope : Envelope) (value : RuntimeVal) : ByteArray :=
  envelope.leading ++ encode value ++ envelope.extension

theorem new_persistent_bytes (contractId : ByteArray) (key value : RuntimeVal) :
    (freshPersistent contractId key).withValue value =
      writeU32 0 ++ writeU32 6 ++ writeU32 0 ++ writeU32 1 ++ contractId ++
        encode key ++ writeU32 1 ++ encode value ++ writeU32 0 := by
  simp only [freshPersistent, Envelope.withValue, persistentHeader, ByteArray.append_assoc]

end SorobanLean.Host.ContractDataXdr
