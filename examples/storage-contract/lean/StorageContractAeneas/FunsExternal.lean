import StorageContractAeneas.Types

open Aeneas Aeneas.Std Result
open SorobanLean.Host
open SorobanLean.SDK
open SorobanLeanAeneas

namespace StorageContractModel

def limitCodec : Storage.Codec Unit RuntimeVal Std.U32 RuntimeVal HostError where
  encodeKey := fun _ => .symbol "LIMIT".toUTF8
  encodeValue := fun value => .u32 value.bv
  decodeValue := fun
    | .u32 bits => .ok ⟨bits⟩
    | _ => .error .unexpectedType

theorem limitCodec_roundtrip (value : Std.U32) :
    limitCodec.decodeValue (limitCodec.encodeValue value) = .ok value := by
  cases value
  rfl

end StorageContractModel

namespace soroban_sdk_aeneas_shim

def Symbol.short (s : Str) : Result Symbol :=
  if s = toStr "LIMIT" then ok () else fail .panic

namespace Env

def require_auth (env : Env) (author : Address) : Result Env :=
  HostBridge.requireAuth env author

def publish_u32_event (env : Env) (_topic : Symbol) (value : Std.U32) : Result Env :=
  HostBridge.emitEvent env [.symbol "LIMIT".toUTF8] (.u32 value.bv)

def storage_persistent_set (env : Env) (_key : Symbol) (value : Std.U32) : Result Env :=
  HostBridge.storageSet env .persistent StorageContractModel.limitCodec () value

def storage_persistent_get (_ : Type := Std.U32) (env : Env) (_key : Symbol) :
    Result (Option Std.U32) :=
  HostBridge.storageGet env .persistent StorageContractModel.limitCodec ()

end Env
end soroban_sdk_aeneas_shim
