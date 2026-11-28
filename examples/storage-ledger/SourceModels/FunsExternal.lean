import StoragePut.Code.Types
import SorobanLean.SDK.Storage

open Aeneas.Std (Result U64)
open SorobanLean.Host

namespace StoragePut.Code.SourceStorage

def storageKind (kind : U64) : Option Storage.Durability :=
  match kind.val with
  | 0 => some .persistent
  | 1 => some .temporary
  | 2 => some .instance
  | _ => none

def codec : SorobanLean.SDK.Storage.Codec U64 GuestStorage.Word U64 GuestStorage.Word Empty :=
  { encodeKey := fun key => key.bv
    encodeValue := fun value => value.bv
    decodeValue := fun value => .ok ⟨value⟩ }

/-- Model the opaque Rust helper using the storage passed to the state effect. -/
def writeEffect (env : soroban_sdk.env.Env) (kind key value : U64) :
    StateT GuestStorage.Store Result Unit := fun store =>
  match storageKind kind with
  | none => .fail .panic
  | some durability =>
    match SorobanLean.SDK.Storage.set env.context store durability codec key value with
    | .error _ => .fail .panic
    | .ok next => .ok ((), next)

end StoragePut.Code.SourceStorage

/-- Specialize the generated pure interface at the environment's starting
    ledger and erase the final ledger. -/
def write (env : soroban_sdk.env.Env) (kind key value : U64) : Result Unit := do
  let (result, _) ← (StoragePut.Code.SourceStorage.writeEffect env kind key value).run env.initialStore
  pure result
