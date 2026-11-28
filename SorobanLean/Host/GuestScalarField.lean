import SorobanLean.Host.GuestInt256
import SorobanLean.Host.ScalarField
import SorobanLean.Wasm.SorobanMeta

namespace SorobanLean.Host.GuestScalarField

open SorobanLean.Wasm
open GuestObjects (Table Word canonicalObjectWord)
open ScalarField (Field)

inductive BinaryOperation where
  | add | sub | mul
  deriving DecidableEq, Repr

def BinaryOperation.apply : BinaryOperation → Field → Math.Word → Math.Word → Math.Word
  | .add => ScalarField.add
  | .sub => ScalarField.sub
  | .mul => ScalarField.mul

inductive Operation where
  | binary (field : Field) (op : BinaryOperation)
  | pow (field : Field)
  | inv (field : Field)
  deriving DecidableEq, Repr

def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "c", "h" => some (.binary .bls12_381 .add)
  | "c", "i" => some (.binary .bls12_381 .sub)
  | "c", "j" => some (.binary .bls12_381 .mul)
  | "c", "k" => some (.pow .bls12_381)
  | "c", "l" => some (.inv .bls12_381)
  | "c", "s" => some (.binary .bn254 .add)
  | "c", "t" => some (.binary .bn254 .sub)
  | "c", "u" => some (.binary .bn254 .mul)
  | "c", "v" => some (.pow .bn254)
  | "c", "w" => some (.inv .bn254)
  | _, _ => none

def supports (imported : Import) : Bool := (operation imported).isSome

private def Operation.arity : Operation → Nat
  | .binary .. | .pow .. => 2
  | .inv .. => 1

private def Operation.field : Operation → Field
  | .binary field _ | .pow field | .inv field => field

private def minimumProtocol : Field → UInt32
  | .bls12_381 => 22
  | .bn254 => 26

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some op := operation imported | throw .unsupportedImport
  let version ← (SorobanMeta.check wasm).mapError fun error =>
    .hostError error.scError.1 error.scError.2
  if version.protocol < minimumProtocol op.field then throw (.hostError 1 6)
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == Array.replicate op.arity .i64 && signature.result == some .i64 do
    throw .typeMismatch

def readScalar (table : Table) (wire : Word) : Except Trap Math.Word :=
  let translated := if Value.rawTag wire = 12 then wire else canonicalObjectWord wire
  (GuestInt256.readInt256 table .unsigned translated).mapError fun _ => GuestObjects.invalidValue

def readExponent (table : Table) (wire : Word) : Except Trap Word :=
  if Value.rawTag wire = 6 then .ok (ScalarCodec.extendSmall .unsigned 64 (Value.body wire))
  else GuestObjects.readU64 table (canonicalObjectWord wire)

def inversionTrap : ScalarField.InversionError → Trap
  | .invalidInput => .hostError 5 2
  | .internalError => .hostError 5 7

private def execute (table : Table) : Operation → List Wasm.Value → Except Trap (Word × Table)
  | .binary field op, [.i64 lhs, .i64 rhs] => do
    let lhs ← readScalar table lhs
    let rhs ← readScalar table rhs
    GuestInt256.encodeInt256 table .unsigned (op.apply field lhs rhs)
  | .pow field, [.i64 scalar, .i64 exponent] => do
    let scalar ← readScalar table scalar
    let exponent ← readExponent table exponent
    GuestInt256.encodeInt256 table .unsigned (ScalarField.pow field scalar exponent)
  | .inv field, [.i64 scalar] => do
    let scalar ← readScalar table scalar
    let inverse ← (ScalarField.inv field scalar).mapError inversionTrap
    GuestInt256.encodeInt256 table .unsigned inverse
  | _, _ => .error .typeMismatch

def invoke : VM.Host Table := fun imported args memory table =>
  let result : Except Trap (Word × Table) := match operation imported with
    | none => .error .unsupportedImport
    | some op => execute table op args.toList
  match result with
  | .error error => { result := .error error, memory, state := table }
  | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }

theorem read_scalar_small (table : Table) (body : BitVec 56) :
    readScalar table (Value.pack body 12) = .ok (ScalarCodec.extendSmall .unsigned 256 body) := by
  simp [readScalar, GuestInt256.readInt256, GuestInt256.intSmallTag, Except.mapError]

theorem read_scalar_object (table : Table) (value : Math.Word) (capacity : table.size < 2^31) :
    readScalar (table.push (.int256 .unsigned value)) (GuestObjects.reference table.size 70) =
      .ok value := by
  have read := GuestInt256.read_int256_allocated table .unsigned value capacity
  change GuestInt256.readInt256Object (table.push (.int256 .unsigned value)) .unsigned
    (GuestObjects.reference table.size 70#8) = .ok value at read
  simp [readScalar, GuestInt256.readInt256, GuestInt256.intSmallTag, read, Except.mapError]

theorem read_exponent_small (table : Table) (body : BitVec 56) :
    readExponent table (Value.pack body 6) = .ok (ScalarCodec.extendSmall .unsigned 64 body) := by
  simp [readExponent]

theorem read_exponent_object (table : Table) (value : Word) (capacity : table.size < 2^31) :
    readExponent (table.push (.scalar (.u64 value))) (GuestObjects.reference table.size 64) =
      .ok value := by
  have read := GuestObjects.alloc_lookup table (.scalar (.u64 value)) capacity
  change GuestObjects.lookup (table.push (.scalar (.u64 value))) (GuestObjects.reference table.size
    64#8) = .ok (.scalar (.u64 value)) at read
  simp [readExponent, GuestObjects.readU64, read, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem binary_wire (imported : Import) (table next : Table) (memory : Option MemoryState)
    (field : Field) (op : BinaryOperation) (x y out : Word) (lhs rhs : Math.Word)
    (selected : operation imported = some (.binary field op))
    (readLhs : readScalar table x = .ok lhs) (readRhs : readScalar table y = .ok rhs)
    (encoded : GuestInt256.encodeInt256 table .unsigned (op.apply field lhs rhs) = .ok (out, next)) :
    invoke imported #[.i64 x, .i64 y] memory table =
      { result := .ok (some (.i64 out)), memory, state := next } := by
  simp [invoke, selected, execute, readLhs, readRhs, encoded, Bind.bind, Except.bind]

theorem pow_wire (imported : Import) (table next : Table) (memory : Option MemoryState)
    (field : Field) (x y out : Word) (base : Math.Word) (exponent : Word)
    (selected : operation imported = some (.pow field))
    (readBase : readScalar table x = .ok base) (readPower : readExponent table y = .ok exponent)
    (encoded : GuestInt256.encodeInt256 table .unsigned (ScalarField.pow field base exponent) =
      .ok (out, next)) :
    invoke imported #[.i64 x, .i64 y] memory table =
      { result := .ok (some (.i64 out)), memory, state := next } := by
  simp [invoke, selected, execute, readBase, readPower, encoded, Bind.bind, Except.bind]

theorem inv_wire (imported : Import) (table next : Table) (memory : Option MemoryState)
    (field : Field) (x out : Word) (input result : Math.Word)
    (selected : operation imported = some (.inv field))
    (read : readScalar table x = .ok input) (inverted : ScalarField.inv field input = .ok result)
    (encoded : GuestInt256.encodeInt256 table .unsigned result = .ok (out, next)) :
    invoke imported #[.i64 x] memory table =
      { result := .ok (some (.i64 out)), memory, state := next } := by
  simp [invoke, selected, execute, read, inverted, encoded, Bind.bind, Except.bind, Except.mapError]

theorem inv_zero_wire (imported : Import) (table : Table) (memory : Option MemoryState)
    (field : Field) (wire : Word) (input : Math.Word)
    (selected : operation imported = some (.inv field)) (read : readScalar table wire = .ok input)
    (zero : ScalarField.residue field input = 0) :
    invoke imported #[.i64 wire] memory table =
      { result := .error (.hostError 5 2), memory, state := table } := by
  simp [invoke, selected, execute, read, ScalarField.inv_zero _ _ zero, inversionTrap,
    Bind.bind, Except.bind, Except.mapError]

end SorobanLean.Host.GuestScalarField
