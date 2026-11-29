import SorobanLean.Host.GuestInt256
import SorobanLean.Host.GuestStorage

namespace SorobanLean.Host.GuestSymbol

open SorobanLean.Wasm
open GuestObjects (Table Word readSymbolObject)

inductive Operation where
  | copyToMemory | newFromMemory | length | index

def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "b", "h" => some .copyToMemory
  | "b", "j" => some .newFromMemory
  | "b", "l" => some .length
  | "b", "m" => some .index
  | _, _ => none

private def Operation.arity : Operation → Nat
  | .copyToMemory => 4
  | .newFromMemory => 2
  | .length => 1
  | .index => 3

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some op := operation imported | throw .unsupportedImport
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == Array.replicate op.arity .i64 && signature.result == some .i64 do
    throw .typeMismatch

private def readIndex (wire : Word) : Except Trap Nat := (GuestStorage.decodeU32 wire).map UInt32.toNat

def readSymbol (table : Table) (wire : Word) : Except Trap ByteArray :=
  if Value.rawTag wire = SymbolCodec.smallTag then SymbolCodec.decodeSmall wire
  else readSymbolObject table wire

private abbrev Result := Except Trap (Word × Table × Option MemoryState)

private def execute (table : Table) (memory : Option MemoryState) :
    Operation → List Wasm.Value → Result
  | .copyToMemory, [.i64 wire, .i64 bufferPos, .i64 dest, .i64 len] => do
    let bytes ← readSymbolObject table wire
    let next ← SymbolCodec.copyToLinearMemory memory bytes
      (← readIndex bufferPos) (← readIndex dest) (← readIndex len)
    return (Value.fromVoid, table, some next)
  | .newFromMemory, [.i64 start, .i64 len] => do
    let bytes ← SymbolCodec.newFromLinearMemory memory (← readIndex start) (← readIndex len)
    let (wire, next) ← GuestObjects.alloc table (.symbol bytes)
    return (wire, next, memory)
  | .length, [.i64 wire] => do
    let bytes ← readSymbolObject table wire
    return (Value.fromU32 (BitVec.ofNat 32 (SymbolCodec.symbolLen bytes)), table, memory)
  | .index, [.i64 wire, .i64 start, .i64 len] => do
    let bytes ← readSymbol table wire
    let index ← SymbolCodec.indexInLinearMemory memory bytes (← readIndex start) (← readIndex len)
    return (Value.fromU32 (BitVec.ofNat 32 index), table, memory)
  | _, _ => .error .typeMismatch

def invoke : VM.Host Table := fun imported args memory table =>
  let result : Result := match operation imported with
    | none => .error .unsupportedImport
    | some op => execute table memory op args.toList
  match result with
  | .error error => { result := .error error, memory, state := table }
  | .ok (wire, next, memory) => { result := .ok (some (.i64 wire)), memory, state := next }

@[simp] private theorem read_index_from_u32 (bits : BitVec 32) :
    readIndex (Value.fromU32 bits) = .ok bits.toNat := by
  simp [readIndex, GuestStorage.decodeU32, Value.fromU32, Value.tryU32, Except.map]

theorem new_from_memory_wire (table : Table) (memory : Option MemoryState)
    (start len : BitVec 32) (bytes : ByteArray)
    (read : SymbolCodec.newFromLinearMemory memory start.toNat len.toNat = .ok bytes)
    (capacity : table.size < 2^31) :
    invoke ⟨"b", "j", 0⟩ #[.i64 (Value.fromU32 start), .i64 (Value.fromU32 len)] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 74)))
        memory
        state := table.push (.symbol bytes) } := by
  simp [invoke, operation, execute, read, GuestObjects.alloc, GuestObjects.Object.tag,
    capacity, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem copy_to_memory_wire (table : Table) (memory : Option MemoryState) (wire : Word)
    (bufferPos dest len : BitVec 32) (bytes : ByteArray) (updated : MemoryState)
    (found : readSymbolObject table wire = .ok bytes)
    (written : SymbolCodec.copyToLinearMemory memory bytes bufferPos.toNat dest.toNat len.toNat =
      .ok updated) :
    invoke ⟨"b", "h", 0⟩ #[.i64 wire, .i64 (Value.fromU32 bufferPos),
      .i64 (Value.fromU32 dest), .i64 (Value.fromU32 len)] memory table =
      { result := .ok (some (.i64 Value.fromVoid)), memory := some updated, state := table } := by
  simp [invoke, operation, execute, found, written, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem length_wire (table : Table) (memory : Option MemoryState) (wire : Word) (bytes : ByteArray)
    (found : readSymbolObject table wire = .ok bytes) :
    invoke ⟨"b", "l", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (Value.fromU32 (BitVec.ofNat 32 bytes.size))))
        memory
        state := table } := by
  simp [invoke, operation, execute, found, SymbolCodec.symbolLen,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem index_wire (table : Table) (memory : Option MemoryState) (wire : Word)
    (start len : BitVec 32) (bytes : ByteArray) (index : Nat)
    (found : readSymbol table wire = .ok bytes)
    (searched : SymbolCodec.indexInLinearMemory memory bytes start.toNat len.toNat = .ok index) :
    invoke ⟨"b", "m", 0⟩ #[.i64 wire, .i64 (Value.fromU32 start), .i64 (Value.fromU32 len)]
      memory table =
      { result := .ok (some (.i64 (Value.fromU32 (BitVec.ofNat 32 index)))), memory, state := table } := by
  simp [invoke, operation, execute, found, searched, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem invoke_trap (imported : Import) (op : Operation)
    (table : Table) (memory : Option MemoryState) (args : Array Wasm.Value) (trap : Trap)
    (dispatch : operation imported = some op)
    (step : execute table memory op args.toList = .error trap) :
    invoke imported args memory table =
      { result := .error trap, memory, state := table } := by
  simp [invoke, dispatch, step]

theorem copy_to_memory_bad_symbol (table : Table) (memory : Option MemoryState) (wire : Word)
    (bufferPos dest len : BitVec 32) (trap : Trap)
    (found : readSymbolObject table wire = .error trap) :
    invoke ⟨"b", "h", 0⟩ #[.i64 wire, .i64 (Value.fromU32 bufferPos),
      .i64 (Value.fromU32 dest), .i64 (Value.fromU32 len)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "h", 0⟩ .copyToMemory table memory _ trap rfl ?_
  simp [execute, found, Bind.bind, Except.bind]

theorem copy_to_memory_error (table : Table) (memory : Option MemoryState) (wire : Word)
    (bufferPos dest len : BitVec 32) (bytes : ByteArray) (trap : Trap)
    (found : readSymbolObject table wire = .ok bytes)
    (written : SymbolCodec.copyToLinearMemory memory bytes bufferPos.toNat dest.toNat len.toNat =
      .error trap) :
    invoke ⟨"b", "h", 0⟩ #[.i64 wire, .i64 (Value.fromU32 bufferPos),
      .i64 (Value.fromU32 dest), .i64 (Value.fromU32 len)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "h", 0⟩ .copyToMemory table memory _ trap rfl ?_
  simp [execute, found, written, Bind.bind, Except.bind]

theorem new_from_memory_error (table : Table) (memory : Option MemoryState)
    (start len : BitVec 32) (trap : Trap)
    (read : SymbolCodec.newFromLinearMemory memory start.toNat len.toNat = .error trap) :
    invoke ⟨"b", "j", 0⟩ #[.i64 (Value.fromU32 start), .i64 (Value.fromU32 len)] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "j", 0⟩ .newFromMemory table memory _ trap rfl ?_
  simp [execute, read, Bind.bind, Except.bind]

theorem length_bad_symbol (table : Table) (memory : Option MemoryState) (wire : Word) (trap : Trap)
    (found : readSymbolObject table wire = .error trap) :
    invoke ⟨"b", "l", 0⟩ #[.i64 wire] memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "l", 0⟩ .length table memory _ trap rfl ?_
  simp [execute, found, Bind.bind, Except.bind]

theorem index_bad_symbol (table : Table) (memory : Option MemoryState) (wire : Word)
    (start len : BitVec 32) (trap : Trap) (found : readSymbol table wire = .error trap) :
    invoke ⟨"b", "m", 0⟩ #[.i64 wire, .i64 (Value.fromU32 start), .i64 (Value.fromU32 len)]
        memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "m", 0⟩ .index table memory _ trap rfl ?_
  simp [execute, found, Bind.bind, Except.bind]

theorem index_error (table : Table) (memory : Option MemoryState) (wire : Word)
    (start len : BitVec 32) (bytes : ByteArray) (trap : Trap)
    (found : readSymbol table wire = .ok bytes)
    (searched : SymbolCodec.indexInLinearMemory memory bytes start.toNat len.toNat = .error trap) :
    invoke ⟨"b", "m", 0⟩ #[.i64 wire, .i64 (Value.fromU32 start), .i64 (Value.fromU32 len)]
        memory table =
      { result := .error trap, memory, state := table } := by
  refine invoke_trap ⟨"b", "m", 0⟩ .index table memory _ trap rfl ?_
  simp [execute, found, searched, Bind.bind, Except.bind]

end SorobanLean.Host.GuestSymbol
