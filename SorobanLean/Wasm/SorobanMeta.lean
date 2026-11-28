import SorobanLean.Wasm.Syntax

namespace SorobanLean.Wasm.SorobanMeta

/-!
The release Protocol 30 environment check follows the pinned Stellar host's
`ParsedModule::check_meta_section` and `check_contract_interface_version`.
It operates on custom sections in decoded module order. The upstream Wasm
validator, export arity, import gates and experimental `next` feature are
separate from this check.
-/

def sectionName : String := "contractenvmetav0"

def supportedLedgerProtocol : UInt32 := 30

structure InterfaceVersion where
  protocol : UInt32
  preRelease : UInt32
  deriving DecidableEq, Repr

inductive Error where
  | missingSection
  | missingInterfaceVersion
  | xdrLengthLimit
  | invalidXdrDiscriminant
  | ledgerAheadOfHost
  | oldProtocolPreRelease
  | currentProtocolPreReleaseMismatch
  | futureProtocol
  deriving DecidableEq, Repr

/-- Corresponding XDR `ScError` type and code numbers. -/
def Error.scError : Error → UInt32 × UInt32
  | .missingSection | .missingInterfaceVersion | .oldProtocolPreRelease
    | .currentProtocolPreReleaseMismatch | .futureProtocol => (1, 2)
  | .xdrLengthLimit => (2, 5)
  | .invalidXdrDiscriminant => (8, 2)
  | .ledgerAheadOfHost => (2, 7)

def firstSection (sections : List (String × ByteArray)) : Option ByteArray :=
  sections.findSome? fun (name, bytes) => if name = sectionName then some bytes else none

theorem firstSection_match (bytes : ByteArray) (rest : List (String × ByteArray)) :
    firstSection ((sectionName, bytes) :: rest) = some bytes := by
  simp [firstSection]

theorem firstSection_skip (name : String) (bytes : ByteArray)
    (rest : List (String × ByteArray)) (different : name ≠ sectionName) :
    firstSection ((name, bytes) :: rest) = firstSection rest := by
  simp [firstSection, different]

def readU32BE (bytes : ByteArray) (offset : Nat) : Option UInt32 :=
  if h : offset + 4 ≤ bytes.size then
    let a := bytes[offset]'(by omega)
    let b := bytes[offset + 1]'(by omega)
    let c := bytes[offset + 2]'(by omega)
    let d := bytes[offset + 3]'(by omega)
    some (UInt32.ofNat (((a.toNat * 256 + b.toNat) * 256 + c.toNat) * 256 + d.toNat))
  else none

theorem readU32BE_append (bytes suffix : ByteArray) (offset : Nat)
    (size : offset + 4 ≤ bytes.size) :
    readU32BE (bytes ++ suffix) offset = readU32BE bytes offset := by
  have appendedSize : offset + 4 ≤ (bytes ++ suffix).size := by
    rw [ByteArray.size_append]
    omega
  unfold readU32BE
  rw [dite_eq_left appendedSize, dite_eq_left size]
  simp only [
    ByteArray.getElem_append_left (by omega : offset < bytes.size),
    ByteArray.getElem_append_left (by omega : offset + 1 < bytes.size),
    ByteArray.getElem_append_left (by omega : offset + 2 < bytes.size),
    ByteArray.getElem_append_left (by omega : offset + 3 < bytes.size)]

/-- Read only the first entry, as the host calls `next()` once on its XDR
iterator. The payload length is also the XDR reader's byte limit. -/
def decodeFirst (bytes : ByteArray) : Except Error InterfaceVersion :=
  if bytes.size = 0 then .error .missingInterfaceVersion
  else
    match readU32BE bytes 0 with
    | none => .error .xdrLengthLimit
    | some discriminator =>
        if discriminator ≠ 0 then .error .invalidXdrDiscriminant
        else
          match readU32BE bytes 4, readU32BE bytes 8 with
          | some protocol, some preRelease => .ok { protocol, preRelease }
          | _, _ => .error .xdrLengthLimit

theorem decodeFirst_append (bytes suffix : ByteArray) (size : 12 ≤ bytes.size) :
    decodeFirst (bytes ++ suffix) = decodeFirst bytes := by
  have nonempty : bytes.size ≠ 0 := by omega
  have appendedNonempty : (bytes ++ suffix).size ≠ 0 := by
    rw [ByteArray.size_append]
    omega
  simp only [decodeFirst, ite_eq_right nonempty, ite_eq_right appendedNonempty,
    readU32BE_append bytes suffix 0 (by omega),
    readU32BE_append bytes suffix 4 (by omega),
    readU32BE_append bytes suffix 8 (by omega)]

def checkVersion (ledgerProtocol : UInt32) (version : InterfaceVersion) :
    Except Error InterfaceVersion :=
  if supportedLedgerProtocol < ledgerProtocol then .error .ledgerAheadOfHost
  else if version.protocol < ledgerProtocol then
    if version.preRelease = 0 then .ok version else .error .oldProtocolPreRelease
  else if version.protocol = ledgerProtocol then
    if version.preRelease = 0 then .ok version else .error .currentProtocolPreReleaseMismatch
  else .error .futureProtocol

theorem checkVersion_ok (ledgerProtocol : UInt32) (version : InterfaceVersion) :
    checkVersion ledgerProtocol version = .ok version ↔
      ledgerProtocol ≤ supportedLedgerProtocol ∧ version.protocol ≤ ledgerProtocol ∧
      version.preRelease = 0 := by
  unfold checkVersion
  split
  · rename_i h
    simp [UInt32.not_le.mpr h]
  · rename_i ledgerOk
    have led := UInt32.not_lt.mp ledgerOk
    split
    · rename_i old
      split <;> simp_all [UInt32.le_of_lt old]
    · rename_i notOld
      split
      · rename_i current
        split <;> simp_all
      · rename_i notCurrent
        have future : ledgerProtocol < version.protocol :=
          UInt32.lt_of_le_of_ne (UInt32.not_lt.mp notOld) (Ne.symm notCurrent)
        simp [UInt32.not_le.mpr future]

def check (wasm : Module) (ledgerProtocol : UInt32 := supportedLedgerProtocol) :
    Except Error InterfaceVersion := do
  let some bytes := firstSection wasm.custom.toList
    | throw .missingSection
  let version ← decodeFirst bytes
  checkVersion ledgerProtocol version

theorem check_of_first (wasm : Module) (ledgerProtocol : UInt32) (bytes : ByteArray)
    (selected : firstSection wasm.custom.toList = some bytes) :
    check wasm ledgerProtocol = (decodeFirst bytes).bind (checkVersion ledgerProtocol) := by
  simp [check, selected] <;> rfl

end SorobanLean.Wasm.SorobanMeta
