import SorobanLean.Host.Bls12381Hash
import SorobanLean.Host.Bls12381Pairing
import SorobanLean.Host.GuestScalarField

namespace SorobanLean.Host.GuestBls12381

open SorobanLean.Wasm
open Bls12381 (Group Point)
open GuestObjects (Table Word canonicalObjectWord readBytesArgument)

inductive Operation where
  | onCurve | inSubgroup | add | mul | msm | map | hash | pairing
  deriving DecidableEq, Repr

def operation (imported : Import) : Option (Group × Operation) :=
  match imported.moduleName, imported.fieldName with
  | "c", "4" => some (.g1, .inSubgroup)
  | "c", "5" => some (.g1, .add)
  | "c", "6" => some (.g1, .mul)
  | "c", "7" => some (.g1, .msm)
  | "c", "8" => some (.g1, .map)
  | "c", "9" => some (.g1, .hash)
  | "c", "a" => some (.g2, .inSubgroup)
  | "c", "b" => some (.g2, .add)
  | "c", "c" => some (.g2, .mul)
  | "c", "d" => some (.g2, .msm)
  | "c", "e" => some (.g2, .map)
  | "c", "f" => some (.g2, .hash)
  | "c", "g" => some (.g1, .pairing)
  | "c", "x" => some (.g1, .onCurve)
  | "c", "y" => some (.g2, .onCurve)
  | _, _ => none

def supports (imported : Import) : Bool := (operation imported).isSome

def Operation.arity : Operation → Nat
  | .onCurve | .inSubgroup | .map => 1
  | .add | .mul | .msm | .hash | .pairing => 2

def Operation.minimumProtocol : Operation → UInt32
  | .onCurve => 26
  | _ => 22

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some (_, op) := operation imported | throw .unsupportedImport
  let version ← (SorobanMeta.check wasm).mapError fun error =>
    .hostError error.scError.1 error.scError.2
  if version.protocol < op.minimumProtocol then throw (.hostError 1 6)
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == Array.replicate op.arity .i64 && signature.result == some .i64 do
    throw .typeMismatch

def invalidPoint : Trap := .hostError 5 2

inductive Validation where
  | encoding | curve | subgroup
  deriving DecidableEq

def accepts (group : Group) (mode : Validation) (point : Point) : Bool :=
  match mode with
  | .encoding => true
  | .curve => point.onCurve group
  | .subgroup => point.onCurve group && point.inSubgroup

def parse (group : Group) (mode : Validation) (bytes : ByteArray) : Except Trap Point :=
  match Bls12381.decode group bytes with
  | some point => if accepts group mode point then .ok point else .error invalidPoint
  | none => .error invalidPoint

def parseArgument (table : Table) (group : Group) (mode : Validation)
    (wire : Word) : Except Trap Point := do
  let bytes ← readBytesArgument table wire
  parse group mode bytes

def parsePointVector (group : Group) (values : List RuntimeVal) : Except Trap (List Point) :=
  values.mapM fun
    | .bytes bytes => parse group .subgroup bytes
    | _ => .error GuestObjects.unexpectedType

def readVectorArgument (table : Table) (wire : Word) : Except Trap (List RuntimeVal) :=
  GuestObjects.readVector table (canonicalObjectWord wire)

def parseScalarVector (values : List RuntimeVal) : Except Trap (List Nat) :=
  values.mapM fun
    | .int256 .unsigned bits => .ok (ScalarField.residue .bls12_381 bits)
    | _ => .error GuestObjects.unexpectedType

def msm (points : List Point) (scalars : List Nat) : Except Trap Point :=
  if points.isEmpty || points.length != scalars.length then .error invalidPoint
  else .ok ((points.zipWith (fun point scalar => point.mul scalar) scalars).foldl Point.add .infinity)

def pointResult (table : Table) (group : Group) (point : Point) : Except Trap (Word × Table) :=
  GuestObjects.alloc table (.bytes (Bls12381.encode group point))

def execute (table : Table) (group : Group) : Operation → List Wasm.Value → Except Trap (Word × Table)
  | .onCurve, [.i64 wire] => do
    let point ← parseArgument table group .encoding wire
    return (Value.fromBool (point.onCurve group), table)
  | .inSubgroup, [.i64 wire] => do
    let point ← parseArgument table group .curve wire
    return (Value.fromBool point.inSubgroup, table)
  | .add, [.i64 lhs, .i64 rhs] => do
    let lhs ← readBytesArgument table lhs
    let rhs ← readBytesArgument table rhs
    let lhs ← parse group .curve lhs
    let rhs ← parse group .curve rhs
    pointResult table group (lhs.add rhs)
  | .mul, [.i64 point, .i64 scalar] => do
    let bytes ← readBytesArgument table point
    let scalar ← GuestScalarField.readScalar table scalar
    let point ← parse group .subgroup bytes
    pointResult table group (point.mul (ScalarField.residue .bls12_381 scalar))
  | .msm, [.i64 points, .i64 scalars] => do
    let points ← readVectorArgument table points
    let scalars ← readVectorArgument table scalars
    let points ← parsePointVector group points
    let scalars ← parseScalarVector scalars
    let point ← msm points scalars
    pointResult table group point
  | .map, [.i64 element] => do
    let bytes ← readBytesArgument table element
    unless bytes.size = group.coordinateSize do throw invalidPoint
    let input := Bls12381.decodeCoordinate group bytes 0
    unless input.valid do throw invalidPoint
    let some point := Bls12381.mapToCurve group input | throw (.hostError 5 7)
    pointResult table group point
  | .hash, [.i64 message, .i64 domain] => do
    let msg ← readBytesArgument table message
    let dst ← readBytesArgument table domain
    unless 0 < dst.size && dst.size ≤ 255 do throw invalidPoint
    let some point := Bls12381.hashToCurve group msg dst | throw (.hostError 5 7)
    pointResult table group point
  | .pairing, [.i64 g1, .i64 g2] => do
    let g1 ← readVectorArgument table g1
    let g2 ← readVectorArgument table g2
    if g1.isEmpty || g1.length != g2.length then throw invalidPoint
    let g1 ← parsePointVector .g1 g1
    let g2 ← parsePointVector .g2 g2
    let some result := Bls12381.pairingProductIsOne g1 g2 | throw invalidPoint
    return (Value.fromBool result, table)
  | _, _ => .error .typeMismatch

def reply (table : Table) (memory : Option MemoryState) :
    Except Trap (Word × Table) → VM.HostReply Table
  | .error error => { result := .error error, memory, state := table }
  | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }

def invoke : VM.Host Table := fun imported args memory table =>
  reply table memory <| match operation imported with
    | none => .error .unsupportedImport
    | some (group, op) => execute table group op args.toList

theorem point_result_allocated (table : Table) (group : Group) (point : Point)
    (capacity : table.size < 2^31) :
    let output := Bls12381.encode group point
    let next := table.push (.bytes output)
    let wire := GuestObjects.reference table.size 72
    pointResult table group point = .ok (wire, next) ∧
      readBytesArgument next wire = .ok output := by
  have found := GuestObjects.alloc_lookup table (.bytes (Bls12381.encode group point)) capacity
  simp [GuestObjects.Object.tag] at found
  simp [pointResult, GuestObjects.alloc, capacity, GuestObjects.Object.tag, readBytesArgument,
    GuestObjects.readBytes, found, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem parse_spec (group : Group) (mode : Validation) (bytes : ByteArray) (point : Point) :
    parse group mode bytes = .ok point ↔
      Bls12381.decode group bytes = some point ∧ accepts group mode point = true := by
  cases h : Bls12381.decode group bytes with
  | none => simp [parse, h]
  | some decoded =>
    by_cases accepted : accepts group mode decoded = true <;> simp [parse, h, accepted] <;>
      grind

theorem failure_preserves_state (imported : Import) (args : Array Wasm.Value)
    (memory : Option MemoryState) (table : Table) (trap : Trap)
    (failed : (invoke imported args memory table).result = .error trap) :
    invoke imported args memory table = { result := .error trap, memory, state := table } := by
  cases selected : operation imported with
  | none => simp_all [invoke, reply]
  | some op =>
    rcases op with ⟨group, op⟩
    cases executed : execute table group op args.toList with
    | error => simp_all [invoke, reply]
    | ok value => cases value; simp_all [invoke, reply]

theorem on_curve_wire (table : Table) (memory : Option MemoryState)
    (imported : Import) (group : Group) (wire : Word) (point : Point)
    (selected : operation imported = some (group, .onCurve))
    (decoded : parseArgument table group .encoding wire = .ok point) :
    invoke imported #[.i64 wire] memory table =
      { result := .ok (some (.i64 (Value.fromBool (point.onCurve group)))), memory, state := table } := by
  simp [invoke, selected, execute, decoded, reply, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem subgroup_wire (table : Table) (memory : Option MemoryState)
    (imported : Import) (group : Group) (wire : Word) (point : Point)
    (selected : operation imported = some (group, .inSubgroup))
    (decoded : parseArgument table group .curve wire = .ok point) :
    invoke imported #[.i64 wire] memory table =
      { result := .ok (some (.i64 (Value.fromBool point.inSubgroup))), memory, state := table } := by
  simp [invoke, selected, execute, decoded, reply, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem add_wire (table : Table) (memory : Option MemoryState)
    (imported : Import) (group : Group) (lhs rhs : Word) (left right : ByteArray) (p q : Point)
    (selected : operation imported = some (group, .add))
    (readLhs : readBytesArgument table lhs = .ok left)
    (readRhs : readBytesArgument table rhs = .ok right)
    (parsedLhs : parse group .curve left = .ok p)
    (parsedRhs : parse group .curve right = .ok q) :
    invoke imported #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (pointResult table group (p.add q)) := by
  simp [invoke, selected, execute, readLhs, readRhs, parsedLhs, parsedRhs, Bind.bind, Except.bind]

theorem mul_wire (table : Table) (memory : Option MemoryState)
    (imported : Import) (group : Group) (wire scalar : Word) (bytes : ByteArray)
    (point : Point) (bits : Math.Word)
    (selected : operation imported = some (group, .mul))
    (readPoint : readBytesArgument table wire = .ok bytes)
    (readScalar : GuestScalarField.readScalar table scalar = .ok bits)
    (parsedPoint : parse group .subgroup bytes = .ok point) :
    invoke imported #[.i64 wire, .i64 scalar] memory table =
      reply table memory (pointResult table group (point.mul (ScalarField.residue .bls12_381 bits))) := by
  simp [invoke, selected, execute, readPoint, readScalar, parsedPoint, Bind.bind, Except.bind]

theorem msm_wire (table : Table) (memory : Option MemoryState)
    (imported : Import) (group : Group) (pointWire scalarWire : Word)
    (pointValues scalarValues : List RuntimeVal) (points : List Point) (scalars : List Nat)
    (selected : operation imported = some (group, .msm))
    (readPoints : readVectorArgument table pointWire = .ok pointValues)
    (readScalars : readVectorArgument table scalarWire = .ok scalarValues)
    (parsedPoints : parsePointVector group pointValues = .ok points)
    (parsedScalars : parseScalarVector scalarValues = .ok scalars) :
    invoke imported #[.i64 pointWire, .i64 scalarWire] memory table =
      reply table memory (msm points scalars >>= pointResult table group) := by
  simp [invoke, selected, execute, readPoints, readScalars, parsedPoints, parsedScalars,
    Bind.bind, Except.bind]

theorem map_wire (table : Table) (memory : Option MemoryState)
    (imported : Import) (group : Group) (input : Word) (bytes : ByteArray) (point : Point)
    (selected : operation imported = some (group, .map))
    (readInput : readBytesArgument table input = .ok bytes)
    (size : bytes.size = group.coordinateSize)
    (valid : (Bls12381.decodeCoordinate group bytes 0).valid = true)
    (mapped : Bls12381.mapToCurve group (Bls12381.decodeCoordinate group bytes 0) = some point) :
    invoke imported #[.i64 input] memory table = reply table memory (pointResult table group point) := by
  simp [invoke, selected, execute, readInput, size, valid, mapped, Bind.bind, Except.bind]

theorem hash_wire (table : Table) (memory : Option MemoryState)
    (imported : Import) (group : Group) (input domain : Word) (msg dst : ByteArray) (point : Point)
    (selected : operation imported = some (group, .hash))
    (readInput : readBytesArgument table input = .ok msg)
    (readDomain : readBytesArgument table domain = .ok dst)
    (dstMin : 0 < dst.size) (dstMax : dst.size ≤ 255)
    (hashed : Bls12381.hashToCurve group msg dst = some point) :
    invoke imported #[.i64 input, .i64 domain] memory table =
      reply table memory (pointResult table group point) := by
  simp [invoke, selected, execute, readInput, readDomain, dstMin, dstMax, hashed,
    Bind.bind, Except.bind]

theorem pairing_wire (table : Table) (memory : Option MemoryState)
    (imported : Import) (g1Wire g2Wire : Word) (g1Values g2Values : List RuntimeVal)
    (g1 g2 : List Point) (result : Bool)
    (selected : operation imported = some (.g1, .pairing))
    (readG1 : readVectorArgument table g1Wire = .ok g1Values)
    (readG2 : readVectorArgument table g2Wire = .ok g2Values)
    (nonempty : g1Values.isEmpty = false)
    (sameLength : g1Values.length = g2Values.length)
    (parsedG1 : parsePointVector .g1 g1Values = .ok g1)
    (parsedG2 : parsePointVector .g2 g2Values = .ok g2)
    (paired : Bls12381.pairingProductIsOne g1 g2 = some result) :
    invoke imported #[.i64 g1Wire, .i64 g2Wire] memory table =
      { result := .ok (some (.i64 (Value.fromBool result))), memory, state := table } := by
  simp [invoke, selected, execute, readG1, readG2, nonempty, sameLength, parsedG1, parsedG2,
    paired, reply, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-!
Pinned imports. Each theorem fixes module `c` and one field; `operation` is
discharged inside the proof. The VM result is the Lean curve function from the
corresponding `*_wire` theorem. Nothing here equates that function to a pinned
Rust crate. Resource charges are outside.
-/

theorem g1_on_curve_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (point : Point)
    (decoded : parseArgument table .g1 .encoding wire = .ok point) :
    invoke ⟨"c", "x", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (Value.fromBool (point.onCurve .g1)))), memory, state := table } :=
  on_curve_wire table memory ⟨"c", "x", 0⟩ .g1 wire point rfl decoded

theorem g2_on_curve_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (point : Point)
    (decoded : parseArgument table .g2 .encoding wire = .ok point) :
    invoke ⟨"c", "y", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (Value.fromBool (point.onCurve .g2)))), memory, state := table } :=
  on_curve_wire table memory ⟨"c", "y", 0⟩ .g2 wire point rfl decoded

theorem g1_in_subgroup_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (point : Point)
    (decoded : parseArgument table .g1 .curve wire = .ok point) :
    invoke ⟨"c", "4", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (Value.fromBool point.inSubgroup))), memory, state := table } :=
  subgroup_wire table memory ⟨"c", "4", 0⟩ .g1 wire point rfl decoded

theorem g2_in_subgroup_vm (table : Table) (memory : Option MemoryState)
    (wire : Word) (point : Point)
    (decoded : parseArgument table .g2 .curve wire = .ok point) :
    invoke ⟨"c", "a", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (Value.fromBool point.inSubgroup))), memory, state := table } :=
  subgroup_wire table memory ⟨"c", "a", 0⟩ .g2 wire point rfl decoded

theorem g1_add_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (left right : ByteArray) (p q : Point)
    (readLhs : readBytesArgument table lhs = .ok left)
    (readRhs : readBytesArgument table rhs = .ok right)
    (parsedLhs : parse .g1 .curve left = .ok p)
    (parsedRhs : parse .g1 .curve right = .ok q) :
    invoke ⟨"c", "5", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (pointResult table .g1 (p.add q)) :=
  add_wire table memory ⟨"c", "5", 0⟩ .g1 lhs rhs left right p q rfl readLhs readRhs parsedLhs parsedRhs

theorem g2_add_vm (table : Table) (memory : Option MemoryState)
    (lhs rhs : Word) (left right : ByteArray) (p q : Point)
    (readLhs : readBytesArgument table lhs = .ok left)
    (readRhs : readBytesArgument table rhs = .ok right)
    (parsedLhs : parse .g2 .curve left = .ok p)
    (parsedRhs : parse .g2 .curve right = .ok q) :
    invoke ⟨"c", "b", 0⟩ #[.i64 lhs, .i64 rhs] memory table =
      reply table memory (pointResult table .g2 (p.add q)) :=
  add_wire table memory ⟨"c", "b", 0⟩ .g2 lhs rhs left right p q rfl readLhs readRhs parsedLhs parsedRhs

theorem g1_mul_vm (table : Table) (memory : Option MemoryState)
    (wire scalar : Word) (bytes : ByteArray) (point : Point) (bits : Math.Word)
    (readPoint : readBytesArgument table wire = .ok bytes)
    (readScalar : GuestScalarField.readScalar table scalar = .ok bits)
    (parsedPoint : parse .g1 .subgroup bytes = .ok point) :
    invoke ⟨"c", "6", 0⟩ #[.i64 wire, .i64 scalar] memory table =
      reply table memory (pointResult table .g1 (point.mul (ScalarField.residue .bls12_381 bits))) :=
  mul_wire table memory ⟨"c", "6", 0⟩ .g1 wire scalar bytes point bits rfl
    readPoint readScalar parsedPoint

theorem g2_mul_vm (table : Table) (memory : Option MemoryState)
    (wire scalar : Word) (bytes : ByteArray) (point : Point) (bits : Math.Word)
    (readPoint : readBytesArgument table wire = .ok bytes)
    (readScalar : GuestScalarField.readScalar table scalar = .ok bits)
    (parsedPoint : parse .g2 .subgroup bytes = .ok point) :
    invoke ⟨"c", "c", 0⟩ #[.i64 wire, .i64 scalar] memory table =
      reply table memory (pointResult table .g2 (point.mul (ScalarField.residue .bls12_381 bits))) :=
  mul_wire table memory ⟨"c", "c", 0⟩ .g2 wire scalar bytes point bits rfl
    readPoint readScalar parsedPoint

theorem g1_msm_vm (table : Table) (memory : Option MemoryState)
    (pointWire scalarWire : Word) (pointValues scalarValues : List RuntimeVal)
    (points : List Point) (scalars : List Nat)
    (readPoints : readVectorArgument table pointWire = .ok pointValues)
    (readScalars : readVectorArgument table scalarWire = .ok scalarValues)
    (parsedPoints : parsePointVector .g1 pointValues = .ok points)
    (parsedScalars : parseScalarVector scalarValues = .ok scalars) :
    invoke ⟨"c", "7", 0⟩ #[.i64 pointWire, .i64 scalarWire] memory table =
      reply table memory (msm points scalars >>= pointResult table .g1) :=
  msm_wire table memory ⟨"c", "7", 0⟩ .g1 pointWire scalarWire pointValues scalarValues points
    scalars rfl readPoints readScalars parsedPoints parsedScalars

theorem g2_msm_vm (table : Table) (memory : Option MemoryState)
    (pointWire scalarWire : Word) (pointValues scalarValues : List RuntimeVal)
    (points : List Point) (scalars : List Nat)
    (readPoints : readVectorArgument table pointWire = .ok pointValues)
    (readScalars : readVectorArgument table scalarWire = .ok scalarValues)
    (parsedPoints : parsePointVector .g2 pointValues = .ok points)
    (parsedScalars : parseScalarVector scalarValues = .ok scalars) :
    invoke ⟨"c", "d", 0⟩ #[.i64 pointWire, .i64 scalarWire] memory table =
      reply table memory (msm points scalars >>= pointResult table .g2) :=
  msm_wire table memory ⟨"c", "d", 0⟩ .g2 pointWire scalarWire pointValues scalarValues points
    scalars rfl readPoints readScalars parsedPoints parsedScalars

theorem g1_map_vm (table : Table) (memory : Option MemoryState)
    (input : Word) (bytes : ByteArray) (point : Point)
    (readInput : readBytesArgument table input = .ok bytes)
    (size : bytes.size = (Group.g1).coordinateSize)
    (valid : (Bls12381.decodeCoordinate .g1 bytes 0).valid = true)
    (mapped : Bls12381.mapToCurve .g1 (Bls12381.decodeCoordinate .g1 bytes 0) = some point) :
    invoke ⟨"c", "8", 0⟩ #[.i64 input] memory table =
      reply table memory (pointResult table .g1 point) :=
  map_wire table memory ⟨"c", "8", 0⟩ .g1 input bytes point rfl readInput size valid mapped

theorem g2_map_vm (table : Table) (memory : Option MemoryState)
    (input : Word) (bytes : ByteArray) (point : Point)
    (readInput : readBytesArgument table input = .ok bytes)
    (size : bytes.size = (Group.g2).coordinateSize)
    (valid : (Bls12381.decodeCoordinate .g2 bytes 0).valid = true)
    (mapped : Bls12381.mapToCurve .g2 (Bls12381.decodeCoordinate .g2 bytes 0) = some point) :
    invoke ⟨"c", "e", 0⟩ #[.i64 input] memory table =
      reply table memory (pointResult table .g2 point) :=
  map_wire table memory ⟨"c", "e", 0⟩ .g2 input bytes point rfl readInput size valid mapped

theorem g1_hash_vm (table : Table) (memory : Option MemoryState)
    (input domain : Word) (msg dst : ByteArray) (point : Point)
    (readInput : readBytesArgument table input = .ok msg)
    (readDomain : readBytesArgument table domain = .ok dst)
    (dstMin : 0 < dst.size) (dstMax : dst.size ≤ 255)
    (hashed : Bls12381.hashToCurve .g1 msg dst = some point) :
    invoke ⟨"c", "9", 0⟩ #[.i64 input, .i64 domain] memory table =
      reply table memory (pointResult table .g1 point) :=
  hash_wire table memory ⟨"c", "9", 0⟩ .g1 input domain msg dst point rfl
    readInput readDomain dstMin dstMax hashed

theorem g2_hash_vm (table : Table) (memory : Option MemoryState)
    (input domain : Word) (msg dst : ByteArray) (point : Point)
    (readInput : readBytesArgument table input = .ok msg)
    (readDomain : readBytesArgument table domain = .ok dst)
    (dstMin : 0 < dst.size) (dstMax : dst.size ≤ 255)
    (hashed : Bls12381.hashToCurve .g2 msg dst = some point) :
    invoke ⟨"c", "f", 0⟩ #[.i64 input, .i64 domain] memory table =
      reply table memory (pointResult table .g2 point) :=
  hash_wire table memory ⟨"c", "f", 0⟩ .g2 input domain msg dst point rfl
    readInput readDomain dstMin dstMax hashed

theorem pairing_vm (table : Table) (memory : Option MemoryState)
    (g1Wire g2Wire : Word) (g1Values g2Values : List RuntimeVal)
    (g1 g2 : List Point) (result : Bool)
    (readG1 : readVectorArgument table g1Wire = .ok g1Values)
    (readG2 : readVectorArgument table g2Wire = .ok g2Values)
    (nonempty : g1Values.isEmpty = false)
    (sameLength : g1Values.length = g2Values.length)
    (parsedG1 : parsePointVector .g1 g1Values = .ok g1)
    (parsedG2 : parsePointVector .g2 g2Values = .ok g2)
    (paired : Bls12381.pairingProductIsOne g1 g2 = some result) :
    invoke ⟨"c", "g", 0⟩ #[.i64 g1Wire, .i64 g2Wire] memory table =
      { result := .ok (some (.i64 (Value.fromBool result))), memory, state := table } :=
  pairing_wire table memory ⟨"c", "g", 0⟩ g1Wire g2Wire g1Values g2Values g1 g2 result rfl
    readG1 readG2 nonempty sameLength parsedG1 parsedG2 paired

end SorobanLean.Host.GuestBls12381
