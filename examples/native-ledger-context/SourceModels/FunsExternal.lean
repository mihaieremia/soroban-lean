module
public import Aeneas
public import NativeLedgerContext.Code.Types
@[expose] public section

open Aeneas Aeneas.Std
open NativeLedgerContext.Code

@[rust_fun "core::cell::{core::ops::deref::Deref<core::cell::Ref<'0, @T>, @T>}::deref"]
def core.cell.Ref.Insts.CoreOpsDerefDeref.deref {T : Type} (value : core.cell.Ref T) : Result T :=
  .ok value

@[rust_fun "core::option::{core::option::Option<@T>}::as_ref"]
def core.option.Option.as_ref {T : Type} (value : Option T) : Result (Option T) :=
  .ok value

@[rust_fun "core::option::{core::option::Option<@T>}::ok_or_else"]
def core.option.Option.ok_or_else {T E F : Type _} (callback : core.ops.function.FnOnce F Unit E)
    (value : Option T) (f : F) : Result (core.result.Result T E) :=
  match value with
  | some item => .ok (.Ok item)
  | none => do
    let error ← callback.call_once f ()
    .ok (.Err error)

namespace NativeLedgerContext.Code

def packError (kind code : I32) : soroban_env_common.error.Error :=
  ⟨code.bv ++ kind.bv.setWidth 24 ++ (3 : BitVec 8)⟩

def host.error.Host.err (_ : host.Host)
    (kind : stellar_xdr.generated.sc_error_type.ScErrorType)
    (code : stellar_xdr.generated.sc_error_code.ScErrorCode)
    (_ : Str) (_ : Slice soroban_env_common.val.Val) : Result host.error.HostError :=
  .ok ⟨packError (read_discriminant kind) (read_discriminant code), none⟩

def ledgerError : host.error.HostError := ⟨packError 2#i32 7#i32, none⟩

def LedgerSnapshot.toNative (snapshot : LedgerSnapshot) : ledger_info.LedgerInfo :=
  ⟨snapshot.protocolVersion, snapshot.sequence, snapshot.timestamp, snapshot.networkId,
    snapshot.baseReserve, snapshot.minTempEntryTtl, snapshot.minPersistentEntryTtl,
    snapshot.maxEntryTtl⟩

def host.Host.try_borrow_ledger (self : host.Host) :
    Result (core.result.Result (core.cell.Ref (Option ledger_info.LedgerInfo)) host.error.HostError) :=
  .ok (if self.borrowBlocked then .Err ledgerError else .Ok (self.ledger.map LedgerSnapshot.toNative))

/-- Native host object handles use odd indices before guest-relative marshalling. -/
def absoluteU64Reference (index : Nat) : U64 :=
  ⟨BitVec.ofNat 32 (2 * index + 1) ++ (0 : BitVec 24) ++ (64 : BitVec 8)⟩

def host.Host.allocateU64 (self : host.Host) (value : U64) :
    core.result.Result U64 host.error.HostError :=
  match self.allocateU64Index value with
  | .ok index => .Ok (absoluteU64Reference index)
  | .error error => .Err ⟨error, none⟩

def host.Host.Insts.Soroban_env_hostHostTimestamp_extractionObjectAllocation.obj_from_u64
    (self : host.Host) (value : U64) :
    Result (core.result.Result soroban_env_common.num.U64Object host.error.HostError) :=
  .ok (self.allocateU64 value)

end NativeLedgerContext.Code
