import SorobanLean.Host.AccountCallback

namespace AccountCallbackTests
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.Host.Dispatch
open SorobanLean.Host.AccountCallback

def parent : Target := ⟨1, "start", []⟩
def ctx : Context :=
  { storage := ⟨1, fun _ => some .readWrite, 119, 199⟩
    ttlContext := ⟨(), fun _ => some .readOnly, 119, 199⟩
    time := ⟨100,1099⟩
    signedAuthorization := some ⟨Vector.replicate 32 0, ⟨100,1099⟩,
      ⟨(), fun _ => some .readWrite, 119, 199⟩⟩
    source := 4 }

def ledger : ContractTtl.State := fun slot =>
  match slot.key with
  | .instance id => some ⟨.instance (.wasm id), some 900⟩
  | .code _ => some ⟨.wasmCode, some 900⟩
  | _ => none

def source := SourceAccountAuth.State.start 4 parent []
def pending : Pending :=
  { source := 4, frames := [parent], trackers := [], nonces := fun _ => none
    effects := ⟨fun _ => none, {}, [], ledger, #[]⟩ }

def check : SignedAuthorization.Check :=
  ⟨.contract 3, ⟨Array.replicate 32 0⟩, .u32 42, [.void], none⟩

/-- A synthetic account body records the supplied signature in its own storage. -/
def registry (result : RuntimeVal) : Registry := fun exec name =>
  if exec = .wasm 3 ∧ name = "__check_auth" then
    some fun c args => do
      let [.bytes _, signature, .vector _] := args | Action.fail (.contractError 1)
      Action.put c .persistent (.u32 7) signature
      Action.publish c [] signature
      pure result
  else none

def slot : Storage.Slot Auth.ContractId RuntimeVal := ⟨3, .persistent, .u32 7⟩

theorem commit :
    ∃ checked, authenticate (registry .void) ctx source pending check = .ok checked ∧
      checked.frames = [parent] ∧ checked.effects.delegatedAuth = [] ∧
      checked.effects.store slot = some ⟨.u32 42, some 199⟩ ∧
      checked.effects.events.toList = [⟨3, [], .u32 42, false, true⟩] := by
  refine ⟨_, rfl, rfl, rfl, ?_, rfl⟩
  exact Storage.update_slot_same pending.effects.store slot (some ⟨.u32 42, some 199⟩)

theorem requires_void :
    authenticate (registry (.u32 1)) ctx source pending check = .error HostError.unexpectedType := rfl

theorem returned_error :
    authenticate (registry (.error ⟨0, 27⟩)) ctx source pending check =
      .error (.contractError 27) := rfl

theorem missing_handler :
    authenticate (fun _ _ => none) ctx source pending check = .error .unsupportedValue := rfl

theorem reserved_public :
    let s := start source pending ⟨.void, .void, none⟩
    (invoke (registry .void) ctx (request 3 check)).run s = (.error (.hostError 2 6), s) := rfl

def self : Target := ⟨3, "admin", []⟩

theorem immediate_self :
    ∃ checked, authenticate (registry .void) ctx source {pending with frames := [self]} check =
      .ok checked ∧ checked.frames = [self] := ⟨_, rfl, rfl⟩

theorem non_immediate :
    authenticate (registry .void) ctx source {pending with frames := [parent, self]} check =
      .error (.hostError 2 6) := rfl

/-- Executable integration through matching, digest, callback, and nonce commit.
These #guard evaluations supplement the kernel-checked theorems above. -/
def initial (expiration : UInt32) : Except HostError State := do
  let root := AuthPayload.Invocation.node (.contract (.contract 1) "start".toUTF8 []) []
  let cred : SignedAuthorization.AddressCredential :=
    ⟨.contract 3, .withAddress, 23, expiration, .u32 42, none⟩
  let manager ← SignedAuthorization.State.start 4 [⟨.address cred, root⟩] (fun _ => none) () parent
  return { auth := source, signedAuthorization := some manager, store := fun _ => none,
           contractTtl := ledger, events := #[] }

def credentialTest (expiration : UInt32) : Bool := Id.run do
  let .ok initial := initial expiration | return false
  let (result, s) := atomic (registry .void) ctx initial (.contract 3)
  let nonce := nonceSlot ⟨.contract 3, 23⟩
  if expiration = 99 then
    let .error e := result | return false
    return e == AuthNonce.invalidExpiration && (s.store nonce).isNone &&
      (s.store slot).isNone && s.events.isEmpty
  let .ok () := result | return false
  let some ⟨.u32 42, some 199⟩ := s.store slot | return false
  let some ⟨.void, some 200⟩ := s.store nonce | return false
  return s.events.size == 1

#guard credentialTest 200
#guard credentialTest 99

def walletCaller (abort : Bool) : Registry := fun exec name =>
  if exec = .wasm 1 ∧ name = "start" then
    some fun c _ => do
      requireAuth (registry .void) c (.contract 3)
      if abort then Action.fail (.contractError 17) else pure .void
  else none

/-- A successful callback and nonce write remain tentative until the
parent finishes. Exercise the actual dispatch and signer paths together. -/
def nested (abort : Bool) : Bool := Id.run do
  let .ok active := initial 200 | return false
  let before := popAuthFrame active
  let (result, s) := (invoke (walletCaller abort) ctx parent).run before
  let nonce := nonceSlot ⟨.contract 3, 23⟩
  let some manager := s.signedAuthorization | return false
  let some a := ctx.signedAuthorization | return false
  let tracked := manager.nonces (a.nonceContext.slot .temporary ⟨.contract 3, 23⟩)
  if !s.activeFrames.isEmpty then return false
  if abort then
    let .error (.contractError 17) := result | return false
    return (s.store nonce).isNone && tracked.isNone && (s.store slot).isNone &&
      s.events.size == 1 && (Events.Buffer.contractEvents s.events).isEmpty
  let .ok .void := result | return false
  let some ⟨.u32 42, some 199⟩ := s.store slot | return false
  let some ⟨.void, some 200⟩ := s.store nonce | return false
  let some ⟨(), some 200⟩ := tracked | return false
  return (Events.Buffer.contractEvents s.events).length == 1

#guard nested false
#guard nested true

end AccountCallbackTests
#assert_module_standard_axioms
