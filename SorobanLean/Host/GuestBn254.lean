import SorobanLean.Host.Bn254Pairing
import SorobanLean.Host.GuestScalarField

namespace SorobanLean.Host.GuestBn254

open SorobanLean.Wasm
open GuestObjects (Table Word canonicalObjectWord readBytesArgument unexpectedType)

inductive Operation where
  | add | mul | msm | isOnCurve | pairing
  deriving DecidableEq, Repr

def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "c", "m" => some .add
  | "c", "n" => some .mul
  | "c", "o" => some .pairing
  | "c", "r" => some .msm
  | "c", "z" => some .isOnCurve
  | _, _ => none

def supports (imported : Import) : Bool := (operation imported).isSome

def Operation.arity : Operation → Nat
  | .isOnCurve => 1
  | _ => 2

def Operation.minimumProtocol : Operation → UInt32
  | .add | .mul | .pairing => 25
  | .msm | .isOnCurve => 26

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some op := operation imported | throw .unsupportedImport
  let version ← (SorobanMeta.check wasm).mapError fun error =>
    .hostError error.scError.1 error.scError.2
  if version.protocol < op.minimumProtocol then throw (.hostError 1 6)
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == Array.replicate op.arity .i64 && signature.result == some .i64 do
    throw .typeMismatch

def cryptoInvalid : Trap := .hostError 5 2

private def requireCrypto (value : Option α) : Except Trap α :=
  match value with
  | some value => .ok value
  | none => .error cryptoInvalid

def checkPoint (bytes : ByteArray) : Except Trap Bn254.G1 :=
  requireCrypto (Bn254.decodeCheckedG1 bytes)

def readVectorArgument (table : Table) (wire : Word) : Except Trap (List RuntimeVal) :=
  GuestObjects.readVector table (canonicalObjectWord wire)

def parsePoints (values : List RuntimeVal) : Except Trap (List Bn254.G1) :=
  values.mapM fun value => match value with
    | .bytes bytes => checkPoint bytes
    | _ => .error unexpectedType

def parseG2Points (values : List RuntimeVal) : Except Trap (List Bn254.G2) :=
  values.mapM fun value => match value with
    | .bytes bytes => requireCrypto (Bn254.decodeCheckedG2 bytes)
    | _ => .error unexpectedType

def parseScalars (values : List RuntimeVal) : Except Trap (List Math.Word) :=
  values.mapM fun value => match value with
    | .int256 .unsigned scalar => .ok scalar
    | _ => .error unexpectedType

def encodePoint (table : Table) (point : Bn254.G1) : Except Trap (Word × Table) :=
  GuestObjects.alloc table (.bytes (Bn254.encodeG1 point))

def boolWord (flag : Bool) : Word := if flag then 1 else 0

def execute (table : Table) : Operation → List Wasm.Value → Except Trap (Word × Table)
  | .add, [.i64 lhs, .i64 rhs] => do
    let lhs ← readBytesArgument table lhs
    let rhs ← readBytesArgument table rhs
    let p ← checkPoint lhs
    let q ← checkPoint rhs
    encodePoint table (p.add q)
  | .mul, [.i64 point, .i64 scalar] => do
    let bytes ← readBytesArgument table point
    let scalar ← GuestScalarField.readScalar table scalar
    let point ← checkPoint bytes
    encodePoint table (point.mulScalar scalar)
  | .msm, [.i64 points, .i64 scalars] => do
    let points ← readVectorArgument table points
    let scalars ← readVectorArgument table scalars
    let points ← parsePoints points
    let scalars ← parseScalars scalars
    let point ← requireCrypto (Bn254.msm points scalars)
    encodePoint table point
  | .pairing, [.i64 left, .i64 right] => do
    let left ← readVectorArgument table left
    let right ← readVectorArgument table right
    if left.isEmpty || left.length != right.length then throw cryptoInvalid
    let left ← parsePoints left
    let right ← parseG2Points right
    let checked ← requireCrypto (Bn254.pairingCheck left right)
    return (boolWord checked, table)
  | .isOnCurve, [.i64 point] => do
    let bytes ← readBytesArgument table point
    let point ← requireCrypto (Bn254.decodeG1 bytes)
    return (boolWord point.isOnCurve, table)
  | _, _ => .error .typeMismatch

def invoke : VM.Host Table := fun imported args memory table =>
  let result : Except Trap (Word × Table) := match operation imported with
    | none => .error .unsupportedImport
    | some op => execute table op args.toList
  match result with
  | .error error => { result := .error error, memory, state := table }
  | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }

theorem add_wire (imported : Import) (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : ByteArray) (p q : Bn254.G1)
    (selected : operation imported = some .add)
    (readLhs : readBytesArgument table lhs = .ok x)
    (readRhs : readBytesArgument table rhs = .ok y)
    (checkLhs : checkPoint x = .ok p) (checkRhs : checkPoint y = .ok q)
    (capacity : table.size < 2^31) :
    invoke imported #[.i64 lhs, .i64 rhs] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72))), memory,
        state := table.push (.bytes (Bn254.encodeG1 (p.add q))) } := by
  simp [invoke, selected, execute, readLhs, readRhs, checkLhs, checkRhs, encodePoint,
    GuestObjects.alloc, GuestObjects.Object.tag, capacity, Bind.bind, Except.bind]

theorem mul_wire (imported : Import) (table : Table) (memory : Option MemoryState)
    (point scalar : Word) (bytes : ByteArray) (p : Bn254.G1) (n : Math.Word)
    (selected : operation imported = some .mul)
    (readPoint : readBytesArgument table point = .ok bytes)
    (readScalar : GuestScalarField.readScalar table scalar = .ok n)
    (checked : checkPoint bytes = .ok p) (capacity : table.size < 2^31) :
    invoke imported #[.i64 point, .i64 scalar] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72))), memory,
        state := table.push (.bytes (Bn254.encodeG1 (p.mulScalar n))) } := by
  simp [invoke, selected, execute, readPoint, readScalar, checked, encodePoint,
    GuestObjects.alloc, GuestObjects.Object.tag, capacity, Bind.bind, Except.bind]

theorem msm_wire (imported : Import) (table : Table) (memory : Option MemoryState)
    (points scalars : Word) (pointValues scalarValues : List RuntimeVal)
    (ps : List Bn254.G1) (ns : List Math.Word) (output : Bn254.G1)
    (selected : operation imported = some .msm)
    (readPoints : readVectorArgument table points = .ok pointValues)
    (readScalars : readVectorArgument table scalars = .ok scalarValues)
    (checkedPoints : parsePoints pointValues = .ok ps)
    (checkedScalars : parseScalars scalarValues = .ok ns)
    (computed : Bn254.msm ps ns = some output) (capacity : table.size < 2^31) :
    invoke imported #[.i64 points, .i64 scalars] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72))), memory,
        state := table.push (.bytes (Bn254.encodeG1 output)) } := by
  simp [invoke, selected, execute, readPoints, readScalars, checkedPoints, checkedScalars,
    computed, requireCrypto, encodePoint, GuestObjects.alloc, GuestObjects.Object.tag,
    capacity, Bind.bind, Except.bind]

theorem on_curve_wire (imported : Import) (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray) (point : Bn254.G1)
    (selected : operation imported = some .isOnCurve)
    (readPoint : readBytesArgument table wire = .ok bytes)
    (decoded : Bn254.decodeG1 bytes = some point) :
    invoke imported #[.i64 wire] memory table =
      { result := .ok (some (.i64 (boolWord point.isOnCurve))), memory, state := table } := by
  simp [invoke, selected, execute, readPoint, decoded, requireCrypto,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem on_curve_malformed_wire (imported : Import) (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray)
    (selected : operation imported = some .isOnCurve)
    (readPoint : readBytesArgument table wire = .ok bytes)
    (decoded : Bn254.decodeG1 bytes = none) :
    invoke imported #[.i64 wire] memory table =
      { result := .error cryptoInvalid, memory, state := table } := by
  simp [invoke, selected, execute, readPoint, decoded, requireCrypto, Bind.bind, Except.bind]

theorem pairing_wire (imported : Import) (table : Table) (memory : Option MemoryState)
    (left right : Word) (leftValues rightValues : List RuntimeVal)
    (ps : List Bn254.G1) (qs : List Bn254.G2) (flag : Bool)
    (selected : operation imported = some .pairing)
    (readLeft : readVectorArgument table left = .ok leftValues)
    (readRight : readVectorArgument table right = .ok rightValues)
    (nonempty : leftValues.isEmpty = false) (sameLength : leftValues.length = rightValues.length)
    (checkedLeft : parsePoints leftValues = .ok ps)
    (checkedRight : parseG2Points rightValues = .ok qs)
    (computed : Bn254.pairingCheck ps qs = some flag) :
    invoke imported #[.i64 left, .i64 right] memory table =
      { result := .ok (some (.i64 (boolWord flag))), memory, state := table } := by
  simp [invoke, selected, execute, readLeft, readRight, nonempty, sameLength, checkedLeft,
    checkedRight, computed, requireCrypto, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-!
Pinned imports. Each theorem fixes module `c` and one field; `operation` is
discharged inside the proof. The VM result is the Lean BN254 function from the
corresponding `*_wire` theorem. Nothing here equates that function to a pinned
Rust crate. Resource charges are outside.
-/

theorem g1_add_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (x y : ByteArray) (p q : Bn254.G1)
    (readLhs : readBytesArgument table lhs = .ok x)
    (readRhs : readBytesArgument table rhs = .ok y)
    (checkLhs : checkPoint x = .ok p) (checkRhs : checkPoint y = .ok q)
    (capacity : table.size < 2^31) :
    invoke ⟨"c", "m", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72))), memory,
        state := table.push (.bytes (Bn254.encodeG1 (p.add q))) } :=
  add_wire ⟨"c", "m", 0⟩ table memory lhs rhs x y p q rfl readLhs readRhs checkLhs checkRhs capacity

theorem g1_mul_vm (table : Table) (memory : Option MemoryState)
    (point scalar : Word) (bytes : ByteArray) (p : Bn254.G1) (n : Math.Word)
    (readPoint : readBytesArgument table point = .ok bytes)
    (readScalar : GuestScalarField.readScalar table scalar = .ok n)
    (checked : checkPoint bytes = .ok p) (capacity : table.size < 2^31) :
    invoke ⟨"c", "n", 0⟩ #[.i64 point, .i64 scalar] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72))), memory,
        state := table.push (.bytes (Bn254.encodeG1 (p.mulScalar n))) } :=
  mul_wire ⟨"c", "n", 0⟩ table memory point scalar bytes p n rfl readPoint readScalar checked capacity

theorem g1_msm_vm (table : Table) (memory : Option MemoryState)
    (points scalars : Word) (pointValues scalarValues : List RuntimeVal)
    (ps : List Bn254.G1) (ns : List Math.Word) (output : Bn254.G1)
    (readPoints : readVectorArgument table points = .ok pointValues)
    (readScalars : readVectorArgument table scalars = .ok scalarValues)
    (checkedPoints : parsePoints pointValues = .ok ps)
    (checkedScalars : parseScalars scalarValues = .ok ns)
    (computed : Bn254.msm ps ns = some output) (capacity : table.size < 2^31) :
    invoke ⟨"c", "r", 0⟩ #[.i64 points, .i64 scalars] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 72))), memory,
        state := table.push (.bytes (Bn254.encodeG1 output)) } :=
  msm_wire ⟨"c", "r", 0⟩ table memory points scalars pointValues scalarValues ps ns output rfl
    readPoints readScalars checkedPoints checkedScalars computed capacity

theorem pairing_vm (table : Table) (memory : Option MemoryState)
    (left right : Word) (leftValues rightValues : List RuntimeVal)
    (ps : List Bn254.G1) (qs : List Bn254.G2) (flag : Bool)
    (readLeft : readVectorArgument table left = .ok leftValues)
    (readRight : readVectorArgument table right = .ok rightValues)
    (nonempty : leftValues.isEmpty = false) (sameLength : leftValues.length = rightValues.length)
    (checkedLeft : parsePoints leftValues = .ok ps)
    (checkedRight : parseG2Points rightValues = .ok qs)
    (computed : Bn254.pairingCheck ps qs = some flag) :
    invoke ⟨"c", "o", 0⟩ #[.i64 left, .i64 right] memory table =
      { result := .ok (some (.i64 (boolWord flag))), memory, state := table } :=
  pairing_wire ⟨"c", "o", 0⟩ table memory left right leftValues rightValues ps qs flag rfl
    readLeft readRight nonempty sameLength checkedLeft checkedRight computed

theorem g1_on_curve_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray) (point : Bn254.G1)
    (readPoint : readBytesArgument table wire = .ok bytes)
    (decoded : Bn254.decodeG1 bytes = some point) :
    invoke ⟨"c", "z", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (boolWord point.isOnCurve))), memory, state := table } :=
  on_curve_wire ⟨"c", "z", 0⟩ table memory wire bytes point rfl readPoint decoded

theorem g1_on_curve_malformed_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray)
    (readPoint : readBytesArgument table wire = .ok bytes)
    (decoded : Bn254.decodeG1 bytes = none) :
    invoke ⟨"c", "z", 0⟩ #[.i64 wire] memory table =
      { result := .error cryptoInvalid, memory, state := table } :=
  on_curve_malformed_wire ⟨"c", "z", 0⟩ table memory wire bytes rfl readPoint decoded

end SorobanLean.Host.GuestBn254
