import SorobanLean.Host.ScalarObjects
import SorobanLean.SDK.LifecycleBindings

namespace BindingTests
open SorobanLean.Host LedgerState ScalarObjects ScalarCodec
open SorobanLean.SDK AddressBindings LedgerBindings LifecycleBindings

example : obj_to_i64 (obj_from_i64 (-9223372036854775808)) = Int64.minValue := rfl
example : obj_to_u64 (obj_from_u64 0xffffffffffffffff) = 18446744073709551615 := rfl
example : (obj_from_i128_pieces 0x8000000000000000 1).toInt = -(2^127) + 1 := by decide
example : (obj_from_u128_pieces 0xffffffffffffffff 0xffffffffffffffff).toNat = 2^128 - 1 := by decide
example : timepoint_obj_to_u64 (timepoint_obj_from_u64 (2^63)) = 2^63 := rfl
example : duration_obj_to_u64 (duration_obj_from_u64 0xffffffffffffffff) = 0xffffffffffffffff := rfl
example : strkeyToAddress .void = .error HostError.unexpectedType := rfl
example : strkeyToMuxedAddress (.string ByteArray.empty) = .error HostError.invalidValue := rfl
example (a : StrKey.Address) : muxedAddressToStrkey (addressValue a) = .ok (addressToStrkey a) := by
  cases a <;> rfl
example (a : MuxedStrKey.Address) :
    strkeyToAddress (.bytes (MuxedStrKey.encode a)) = .error HostError.invalidValue :=
  (muxed_roundtrip a).2.2

def ctx : Context :=
  { storage := ⟨1, fun _ => some .readWrite, 110, 200⟩
    ttlContext := ⟨(), fun _ => some .readWrite, 110, 200⟩
    ledgerInfo := some ⟨30,100,1234,Vector.replicate 32 0,1000⟩
    time := ⟨100,1099⟩
    source := 3 }

def initial : State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start 3 ⟨1,"f",[]⟩ []
    contractTtl := fun slot => match slot.key with
      | .instance _ => some ⟨.instance (.wasm 9),some 120⟩
      | .code _ => some ⟨.wasmCode,some 110⟩
      | _ => none
    events := #[] }

def ttls (s : State) :=
  (Storage.ttlAt s.contractTtl (ContractTtl.slot (.instance 1)),
   Storage.ttlAt s.contractTtl (ContractTtl.slot (.code 9)))

example : (extendCurrent ctx initial 50 100).map ttls = .ok (some 200,some 200) := rfl
example : (extendInstance ctx initial (.contract 1) 50 100).map ttls =
    .ok (some 200,some 110) := rfl
example : (extendCode ctx initial (.contract 1) 50 100).map ttls =
    .ok (some 120,some 200) := rfl
example : (extendV2 ctx initial (.contract 1) .instance 100 1 10).map ttls =
    .ok (some 130,some 110) := rfl
example : extendBoth ctx initial (.account 1) 50 100 = .error (.hostError 4 2) := rfl
example : getContractId ctx (.contract 1) ByteArray.empty = .error (.hostError 4 9) := rfl
example (run : Dispatch) : LifecycleBindings.createContract run ctx initial (.contract 1)
    ByteArray.empty ByteArray.empty = .error (.hostError 4 9) := rfl
example : updateCurrentContractWasm ctx initial ByteArray.empty = .error (.hostError 4 9) := rfl

def check : Dispatch := fun _ _ => pure .void
def signer : DelegatedAccountAuth.Signer := .node (.contractAddress 1) .void []
def checking : State :=
  {initial with delegatedAuth := [⟨.void,.void,some {signers := [signer]}⟩]}

example : getDelegatedSigners .checkAuth checking = .ok (.vector [.contractAddress 1]) := rfl
example : delegateAccountAuth check ctx checking .contract (.contract 1) =
    .error (.hostError 2 6) := rfl
-- RuntimeVal equality uses well-founded recursion. Evaluate exhaustion directly.
#guard match delegateAccountAuth check ctx checking .checkAuth (.contract 1) with
  | .error _ => false
  | .ok s => s.activeFrames.length == 1 &&
    match delegateAccountAuth check ctx s .checkAuth (.contract 1) with
    | .error e => e == Auth.invalidInput
    | .ok _ => false
example : nested .prohibited check ctx initial ⟨1,"__constructor",[]⟩ =
    .error (.hostError 2 6) := rfl

-- A constructor event must be attributed to the child. Both creation frames
-- unwind before the caller checks the new executable and updates its own.
def constructor : Dispatch := fun child target => do
  Invocation.publish child [.symbol target.function.toUTF8] (.vector target.args)
  return .void

def deployable : State :=
  {initial with contractTtl := fun slot => match slot.key with
    | .instance id => if id = 1 then initial.contractTtl slot else none
    | _ => initial.contractTtl slot}

def word := Int256Codec.u256_val_to_be_bytes

#guard match createContractWithConstructor constructor ctx deployable (.contract 1)
    (word 9) (word 12) [.u32 42], getContractId ctx (.contract 1) (word 12) with
  | .ok (.contract id, next), .ok (.contract predicted) =>
    id == predicted && next.activeFrames == deployable.activeFrames &&
    next.events == Events.publish #[] id [.symbol "__constructor".toUTF8] (.vector [.u32 42]) &&
    match getAddressExecutable ctx next (.contract id),
        updateCurrentContractWasm ctx next (word 10) with
    | .ok value, .ok updated =>
      value == ContractCreation.executableValue (.wasm 9) && updated.events.size == 2 &&
      ttls updated == ttls initial &&
      match getAddressExecutable ctx updated (.contract 1), getAddressExecutable ctx updated (.contract id) with
      | .ok parent, .ok child => parent == ContractCreation.executableValue (.wasm 10) && child == value
      | _, _ => false
    | _, _ => false
  | _, _ => false

end BindingTests
#assert_module_standard_axioms
