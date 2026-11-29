import SorobanLean.Host.GuestSymbol
import SorobanLean.Host.Poseidon
import SorobanLean.Wasm.SorobanMeta

namespace SorobanLean.Host.GuestPoseidon

open SorobanLean.Wasm
open GuestObjects (Table Word canonicalObjectWord invalidValue)
open ScalarField (Field)

inductive Operation where
  | poseidon | poseidon2
  deriving DecidableEq, Repr

def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "c", "p" => some .poseidon
  | "c", "q" => some .poseidon2
  | _, _ => none

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  unless supports imported do throw .unsupportedImport
  let version ← (SorobanMeta.check wasm).mapError fun error =>
    .hostError error.scError.1 error.scError.2
  if version.protocol < 25 then throw (.hostError 1 6)
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == Array.replicate 8 .i64 && signature.result == some .i64 do
    throw .typeMismatch

def errorTrap : Poseidon.Error → Trap
  | .invalidInput => .hostError 5 2
  | .indexBounds => .hostError 4 1
  | .roundOverflow => .hostError 8 0

def parseField (bytes : ByteArray) : Except Trap Field :=
  if bytes == "BLS12_381".toUTF8 then .ok .bls12_381
  else if bytes == "BN254".toUTF8 then .ok .bn254
  else .error (errorTrap .invalidInput)

def parseScalars (values : List RuntimeVal) : Except Trap (List Math.Word) :=
  values.mapM fun
    | .int256 .unsigned bits => .ok bits
    | _ => .error (errorTrap .invalidInput)

def parseMatrix (field : Field) (values : List RuntimeVal) : Except Trap Poseidon.Matrix :=
  values.mapM fun
    | .vector row => (parseScalars row).map (List.map (ScalarField.residue field))
    | _ => .error (errorTrap .invalidInput)

def parseLayer (op : Operation) (field : Field) (values : List RuntimeVal) :
    Except Trap Poseidon.LinearLayer :=
  match op with
  | .poseidon => (parseMatrix field values).map .mds
  | .poseidon2 => (parseScalars values).map fun entries =>
    .diagonal (entries.map (ScalarField.residue field))

def readVectorArgument (table : Table) (wire : Word) : Except Trap (List RuntimeVal) :=
  GuestObjects.readVector table (canonicalObjectWord wire)

def readSymbolArgument (table : Table) (wire : Word) : Except Trap ByteArray :=
  let wire := if Value.rawTag wire = SymbolCodec.smallTag then wire else canonicalObjectWord wire
  (GuestSymbol.readSymbol table wire).mapError fun _ => invalidValue

def readCount (wire : Word) : Except Trap Nat :=
  ((GuestObjects.readU32 wire).map BitVec.toNat).mapError fun _ => invalidValue

def compute (op : Operation) (symbol : ByteArray) (width degree full partialCount : Nat)
    (input layer constants : List RuntimeVal) : Except Trap (List Math.Word) := do
  let field ← parseField symbol
  let input ← parseScalars input
  let layer ← parseLayer op field layer
  let constants ← parseMatrix field constants
  (Poseidon.permute field ⟨width, degree, full, partialCount, layer, constants⟩ input).mapError errorTrap

def resultObject (output : List Math.Word) : GuestObjects.Object :=
  .vector (output.map fun bits => ⟨.int256 .unsigned bits, none⟩)

def execute (table : Table) (op : Operation) :
    List Wasm.Value → Except Trap (Word × Table)
  | [.i64 input, .i64 symbol, .i64 width, .i64 degree, .i64 full, .i64 partialCount,
      .i64 layer, .i64 constants] => do
    let input ← readVectorArgument table input
    let symbol ← readSymbolArgument table symbol
    let width ← readCount width
    let degree ← readCount degree
    let full ← readCount full
    let partialCount ← readCount partialCount
    let layer ← readVectorArgument table layer
    let constants ← readVectorArgument table constants
    let output ← compute op symbol width degree full partialCount input layer constants
    GuestObjects.alloc table (resultObject output)
  | _ => .error .typeMismatch

def reply (table : Table) (memory : Option MemoryState) :
    Except Trap (Word × Table) → VM.HostReply Table
  | .error error => { result := .error error, memory, state := table }
  | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }

def invoke : VM.Host Table := fun imported args memory table =>
  reply table memory <| match operation imported with
    | none => .error .unsupportedImport
    | some op => execute table op args.toList

@[simp] theorem read_u32 (bits : BitVec 32) :
    readCount (Value.fromU32 bits) = .ok bits.toNat := by
  simp [readCount, GuestObjects.readU32, Value.tryU32, Value.fromU32,
    Pure.pure, Except.pure, Except.map, Except.mapError]

theorem failure_preserves_state (imported : Import) (args : Array Wasm.Value)
    (memory : Option MemoryState) (table : Table) (trap : Trap)
    (failed : (invoke imported args memory table).result = .error trap) :
    invoke imported args memory table = { result := .error trap, memory, state := table } := by
  cases selected : operation imported with
  | none => simp_all [invoke, reply]
  | some op =>
    cases executed : execute table op args.toList with
    | error => simp_all [invoke, reply]
    | ok value => cases value; simp_all [invoke, reply]

theorem permutation_wire (table : Table) (memory : Option MemoryState)
    (imported : Import) (op : Operation) (input symbol layer constants : Word)
    (t d f p : BitVec 32) (values mixing rc : List RuntimeVal) (fieldName : ByteArray)
    (selected : operation imported = some op)
    (readInput : readVectorArgument table input = .ok values)
    (readSymbol : readSymbolArgument table symbol = .ok fieldName)
    (readLayer : readVectorArgument table layer = .ok mixing)
    (readConstants : readVectorArgument table constants = .ok rc) :
    invoke imported
      #[.i64 input, .i64 symbol, .i64 (Value.fromU32 t), .i64 (Value.fromU32 d),
        .i64 (Value.fromU32 f), .i64 (Value.fromU32 p), .i64 layer, .i64 constants] memory table =
      reply table memory
        (compute op fieldName t.toNat d.toNat f.toNat p.toNat values mixing rc >>=
          (GuestObjects.alloc table ∘ resultObject)) := by
  simp [invoke, execute, selected, readInput, readSymbol, readLayer, readConstants,
    Bind.bind, Except.bind]

/-!
Pinned imports `c/p` and `c/q`. `operation` is discharged inside the proof.
The VM result is `compute`, which calls `Poseidon.permute`. That Lean function
is the specification. Nothing here equates it to a pinned Rust crate. Resource
charges are outside.
-/

theorem poseidon_wire (table : Table) (memory : Option MemoryState)
    (input symbol mds constants : Word) (t d f p : BitVec 32)
    (values mixing rc : List RuntimeVal) (fieldName : ByteArray)
    (readInput : readVectorArgument table input = .ok values)
    (readSymbol : readSymbolArgument table symbol = .ok fieldName)
    (readMds : readVectorArgument table mds = .ok mixing)
    (readConstants : readVectorArgument table constants = .ok rc) :
    invoke ⟨"c", "p", 0⟩
      #[.i64 input, .i64 symbol, .i64 (Value.fromU32 t), .i64 (Value.fromU32 d),
        .i64 (Value.fromU32 f), .i64 (Value.fromU32 p), .i64 mds, .i64 constants] memory table =
      reply table memory
        (compute .poseidon fieldName t.toNat d.toNat f.toNat p.toNat values mixing rc >>=
          (GuestObjects.alloc table ∘ resultObject)) :=
  permutation_wire table memory _ _ input symbol mds constants t d f p values mixing rc fieldName
    rfl readInput readSymbol readMds readConstants

theorem poseidon2_wire (table : Table) (memory : Option MemoryState)
    (input symbol diagonal constants : Word) (t d f p : BitVec 32)
    (values mixing rc : List RuntimeVal) (fieldName : ByteArray)
    (readInput : readVectorArgument table input = .ok values)
    (readSymbol : readSymbolArgument table symbol = .ok fieldName)
    (readDiagonal : readVectorArgument table diagonal = .ok mixing)
    (readConstants : readVectorArgument table constants = .ok rc) :
    invoke ⟨"c", "q", 0⟩
      #[.i64 input, .i64 symbol, .i64 (Value.fromU32 t), .i64 (Value.fromU32 d),
        .i64 (Value.fromU32 f), .i64 (Value.fromU32 p), .i64 diagonal, .i64 constants] memory table =
      reply table memory
        (compute .poseidon2 fieldName t.toNat d.toNat f.toNat p.toNat values mixing rc >>=
          (GuestObjects.alloc table ∘ resultObject)) :=
  permutation_wire table memory _ _ input symbol diagonal constants t d f p values mixing rc fieldName
    rfl readInput readSymbol readDiagonal readConstants

end SorobanLean.Host.GuestPoseidon
