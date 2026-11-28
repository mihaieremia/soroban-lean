import SorobanLean.Wasm.Integer
import SorobanLean.Wasm.Memory

namespace SorobanLean.Wasm

inductive ValType where
  | i32
  | i64
  deriving DecidableEq, Repr

inductive Value where
  | i32 (bits : BitVec 32)
  | i64 (bits : BitVec 64)
  deriving DecidableEq, Repr

def Value.type : Value → ValType
  | .i32 _ => .i32
  | .i64 _ => .i64

def ValType.zero : ValType → Value
  | .i32 => .i32 0
  | .i64 => .i64 0

structure FuncType where
  params : Array ValType
  result : Option ValType
  deriving DecidableEq, Repr

structure Import where
  moduleName : String
  fieldName : String
  typeIndex : Nat
  deriving DecidableEq, Repr

inductive Numeric where
  | bin (width : ValType) (op : Integer.BinOp)
  | rel (width : ValType) (op : Integer.RelOp)
  | eqz (width : ValType)
  | un (width : ValType) (op : Integer.UnOp)
  | wrapI64
  | extendI32 (signed : Bool)
  | signExtend (width : ValType) (lowWidth : Nat)
  deriving DecidableEq, Repr

inductive MemoryOp where
  | load (width : ValType) (byteCount : Nat) (signed : Bool)
      (align : Nat) (offset : BitVec 32)
  | store (width : ValType) (byteCount align : Nat) (offset : BitVec 32)
  | size
  | grow
  | copy
  | fill
  | init (segment : Nat)
  | dataDrop (segment : Nat)
  deriving DecidableEq, Repr

inductive Instr where
  | unreachable
  | nop
  | block (result : Option ValType) (body : List Instr)
  | loop (result : Option ValType) (body : List Instr)
  | ite (result : Option ValType) (thenBody elseBody : List Instr)
  | br (depth : Nat)
  | brIf (depth : Nat)
  | brTable (targets : Array Nat) (other : Nat)
  | ret
  | call (index : Nat)
  | callIndirect (typeIndex : Nat)
  | drop
  | select
  | localGet (index : Nat)
  | localSet (index : Nat)
  | localTee (index : Nat)
  | globalGet (index : Nat)
  | globalSet (index : Nat)
  | const (value : Value)
  | numeric (op : Numeric)
  | memory (op : MemoryOp)
  | tableInit (segment : Nat)
  | elemDrop (segment : Nat)
  | tableCopy
  deriving Repr

structure Function where
  typeIndex : Nat
  locals : Array (Nat × ValType)
  body : List Instr
  deriving Repr

structure Limits where
  min : Nat
  max : Option Nat
  deriving DecidableEq, Repr

structure Global where
  init : Value
  mutable : Bool
  deriving Repr

inductive ExportKind where
  | func | table | memory | global
  deriving DecidableEq, Repr

structure Export where
  name : String
  kind : ExportKind
  index : Nat
  deriving Repr

inductive DataSegment where
  | active (offset : BitVec 32) (bytes : ByteArray)
  | passive (bytes : ByteArray)

inductive ElementSegment where
  | active (offset : BitVec 32) (functions : Array Nat)
  | passive (functions : Array Nat)
  | declarative (functions : Array Nat)
  deriving Repr

structure Module where
  types : Array FuncType := #[]
  imports : Array Import := #[]
  functions : Array Function := #[]
  table : Option Limits := none
  memory : Option Limits := none
  globals : Array Global := #[]
  exports : Array Export := #[]
  elements : Array ElementSegment := #[]
  data : Array DataSegment := #[]
  dataCount : Option Nat := none
  custom : Array (String × ByteArray) := #[]

structure MemoryState where
  bytes : Memory.LinearMemory
  maxPages : Nat
  deriving Repr

inductive Trap where
  | unreachable
  | integer (cause : Integer.Trap)
  | memory (cause : Memory.Trap)
  | noMemory
  | noTable
  | stackUnderflow
  | typeMismatch
  | badIndex
  | badBranch
  | immutableGlobal
  | uninitializedElement
  | indirectCallTypeMismatch
  | resourceLimit
  | outOfFuel
  | invalidModule
  | unknownExport
  | unsupportedInstruction
  | unsupportedValue
  | unsupportedImport
  | hostError (kind code : UInt32)
  deriving DecidableEq, Repr

end SorobanLean.Wasm
