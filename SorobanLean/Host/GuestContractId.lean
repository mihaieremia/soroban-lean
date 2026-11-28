import SorobanLean.Host.ContractId
import SorobanLean.Host.GuestXdr

namespace SorobanLean.Host.GuestContractId

open SorobanLean.Wasm
open GuestObjects (Table Word)

private inductive Operation where
  | address | asset

private def operation (imported : Import) : Option Operation :=
  match imported.moduleName, imported.fieldName with
  | "l", "a" => some .address
  | "l", "b" => some .asset
  | _, _ => none

def supports (imported : Import) : Bool := (operation imported).isSome

def linkImport (wasm : Module) (imported : Import) : Except Trap Unit := do
  let some op := operation imported | throw .unsupportedImport
  let some signature := wasm.types[imported.typeIndex]? | throw .badIndex
  let params := match op with
    | .address => #[ValType.i64, ValType.i64]
    | .asset => #[ValType.i64]
  unless signature.params == params && signature.result == some .i64 do throw .typeMismatch

def readDeployer (table : Table) (wire : Word) : Except Trap StrKey.Address := do
  match ← GuestObjects.lookup table (GuestObjects.canonicalObjectWord wire) with
  | .scalar (.address key) => return .account key
  | .contractAddress id => return .contract id
  | _ => throw GuestObjects.invalidValue

def readSalt (input : ByteArray) : Except Trap (BitVec 256) :=
  (Int256Codec.u256_val_from_be_bytes input).mapError fun _ => .hostError 4 9

private def network (info : Option LedgerContext.Info) : Except Trap LedgerContext.NetworkId :=
  match info with
  | some ledger => .ok ledger.networkId
  | none => .error (.hostError 2 7)

private def execute (info : Option LedgerContext.Info) (table : Table) :
    Operation → List Wasm.Value → Except Trap (Word × Table)
  | .address, [.i64 deployer, .i64 saltWire] => do
    let address ← readDeployer table deployer
    let saltBytes ← GuestObjects.readBytesArgument table saltWire
    let salt ← readSalt saltBytes
    let networkId ← network info
    GuestObjects.alloc table (.contractAddress (ContractId.derive networkId (.fromAddress address salt)))
  | .asset, [.i64 assetWire] => do
    let assetBytes ← GuestObjects.readBytesArgument table assetWire
    let asset ← (ContractId.decodeAsset assetBytes).mapError GuestXdr.errorTrap
    let networkId ← network info
    GuestObjects.alloc table (.contractAddress (ContractId.derive networkId (.fromAsset asset)))
  | _, _ => .error .typeMismatch

def invoke (info : Option LedgerContext.Info) : VM.Host Table := fun imported args memory table =>
  let result : Except Trap (Word × Table) := match operation imported with
    | none => .error .unsupportedImport
    | some op => execute info table op args.toList
  match result with
  | .error error => { result := .error error, memory, state := table }
  | .ok (wire, next) => { result := .ok (some (.i64 wire)), memory, state := next }

theorem address_id_wire (info : LedgerContext.Info) (table : Table) (memory : Option MemoryState)
    (deployer saltWire : Word) (address : StrKey.Address) (saltBytes : ByteArray) (salt : BitVec 256)
    (deployerRead : readDeployer table deployer = .ok address)
    (saltRead : GuestObjects.readBytesArgument table saltWire = .ok saltBytes)
    (parsed : readSalt saltBytes = .ok salt) (capacity : table.size < 2^31) :
    invoke (some info) ⟨"l", "a", 0⟩ #[.i64 deployer, .i64 saltWire] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 77)))
        memory
        state := table.push (.contractAddress (ContractId.derive info.networkId (.fromAddress address salt))) } := by
  simp [invoke, operation, execute, deployerRead, saltRead, parsed, network,
    GuestObjects.alloc, capacity, GuestObjects.Object.tag, Bind.bind, Except.bind]

theorem asset_id_wire (info : LedgerContext.Info) (table : Table) (memory : Option MemoryState)
    (wire : Word) (input : ByteArray) (asset : ContractId.Asset)
    (read : GuestObjects.readBytesArgument table wire = .ok input)
    (parsed : ContractId.decodeAsset input = .ok asset) (capacity : table.size < 2^31) :
    invoke (some info) ⟨"l", "b", 0⟩ #[.i64 wire] memory table =
      { result := .ok (some (.i64 (GuestObjects.reference table.size 77)))
        memory
        state := table.push (.contractAddress (ContractId.derive info.networkId (.fromAsset asset))) } := by
  simp [invoke, operation, execute, read, parsed, network, Except.mapError,
    GuestObjects.alloc, capacity, GuestObjects.Object.tag, Bind.bind, Except.bind]

theorem bad_asset_xdr_keeps_state (info : Option LedgerContext.Info) (table : Table)
    (memory : Option MemoryState) (wire : Word) (input : ByteArray) (error : ScValDecode.Error)
    (read : GuestObjects.readBytesArgument table wire = .ok input)
    (failed : ContractId.decodeAsset input = .error error) :
    invoke info ⟨"l", "b", 0⟩ #[.i64 wire] memory table =
      { result := .error (GuestXdr.errorTrap error), memory, state := table } := by
  simp [invoke, operation, execute, read, failed, Except.mapError, Bind.bind, Except.bind]

theorem bad_salt_size (input : ByteArray) (size : input.size ≠ 32) :
    readSalt input = .error (.hostError 4 9) := by
  have spec := Int256Codec.u256_val_from_be_bytes_spec input
  simp only [ite_eq_right size] at spec
  cases parsed : Int256Codec.u256_val_from_be_bytes input <;>
    simp [readSalt, parsed, Except.map, Except.mapError] at spec ⊢

end SorobanLean.Host.GuestContractId
