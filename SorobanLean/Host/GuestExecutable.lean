import SorobanLean.Host.AddressExecutable
import SorobanLean.Host.GuestContractId
import SorobanLean.Host.GuestContractTtl

namespace SorobanLean.Host.GuestExecutable

open SorobanLean.Wasm
open GuestObjects (Table Word)

private inductive Operation where
  | makeTag | lookup

private def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "l", "h" => some .makeTag
  | "a", "6" => some .lookup
  | _, _ => none

private def Operation.minProtocol : Operation → UInt32
  | .makeTag => 28
  | .lookup => 23

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some op := operation imported | throw .unsupportedImport
  let version ← (SorobanMeta.check wasm).mapError fun error =>
    .hostError error.scError.1 error.scError.2
  if version.protocol < op.minProtocol then throw (.hostError 1 6)
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  unless signature.params == #[.i64] && signature.result == some .i64 do throw .typeMismatch

def readTagInput (table : Table) (wire : Word) : Except Trap ByteArray :=
  (GuestObjects.readString table (GuestObjects.canonicalObjectWord wire)).mapError
    fun _ => GuestObjects.invalidValue

private def execute (accounts : AddressExecutable.Accounts) (ctx : ContractTtl.Context)
    (state : ContractTtl.State) (table : Table) :
    Operation → List Wasm.Value → Except Trap (Word × Table)
  | .makeTag, [.i64 wire] => do
    let bytes ← readTagInput table wire
    GuestObjects.alloc table (.executableTag bytes)
  | .lookup, [.i64 wire] => do
    let address ← GuestContractId.readDeployer table wire
    let result ← (AddressExecutable.lookup accounts ctx state address).mapError GuestContractTtl.errorTrap
    GuestInt256.encode table (AddressExecutable.toVal result)
  | _, _ => .error .typeMismatch

def invoke (accounts : AddressExecutable.Accounts) (ctx : ContractTtl.Context)
    (state : ContractTtl.State) : VM.Host Table := fun imported args memory table =>
  let result : Except Trap (Word × Table) := match operation imported with
    | none => .error .unsupportedImport
    | some op => execute accounts ctx state table op args.toList
  match result with
  | .error error => { result := .error error, memory, state := table }
  | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }

theorem create_tag_wire (accounts : AddressExecutable.Accounts) (ctx : ContractTtl.Context)
    (state : ContractTtl.State) (table : Table) (memory : Option MemoryState)
    (wire : Word) (bytes : ByteArray) (read : readTagInput table wire = .ok bytes)
    (capacity : table.size < 2^31) :
    invoke accounts ctx state ⟨"l", "h", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 79)))
        memory
        state := table.push (.executableTag bytes) } := by
  simp [invoke, operation, execute, read, GuestObjects.alloc, capacity, GuestObjects.Object.tag,
    Bind.bind, Except.bind]

theorem create_tag_error_keeps_state (accounts : AddressExecutable.Accounts) (ctx : ContractTtl.Context)
    (state : ContractTtl.State) (table : Table) (memory : Option MemoryState)
    (wire : Word) (error : Trap) (read : readTagInput table wire = .error error) :
    invoke accounts ctx state ⟨"l", "h", 0⟩ #[.i64 wire] memory table =
      { result := .error error, memory, state := table } := by
  simp [invoke, operation, execute, read, Bind.bind, Except.bind]

theorem lookup_wire (accounts : AddressExecutable.Accounts) (ctx : ContractTtl.Context)
    (state : ContractTtl.State) (table next : Table) (memory : Option MemoryState)
    (input output : Word) (address : StrKey.Address) (found : Option AddressExecutable.Executable)
    (read : GuestContractId.readDeployer table input = .ok address)
    (resolved : AddressExecutable.lookup accounts ctx state address = .ok found)
    (encoded : GuestInt256.encode table (AddressExecutable.toVal found) = .ok (output, next)) :
    invoke accounts ctx state ⟨"a", "6", 0⟩ #[.i64 input] memory table =
      { result := .ok (some (.i64 output)), memory, state := next } := by
  simp [invoke, operation, execute, read, resolved, encoded, Except.mapError, Bind.bind, Except.bind]

end SorobanLean.Host.GuestExecutable
