import SorobanLean.Host.ContractCreation
import SorobanLean.Host.ScValEncode
import SorobanLean.Host.Sha256

namespace SorobanLean.Host.AuthPayload

open SorobanLean.Wasm (Trap)
open ScValEncode (writeU32 writeBE encodeOpaque)

inductive Function where
  | contract (address : StrKey.Address) (name : ByteArray) (arguments : List RuntimeVal)
  | create (request : ContractCreation.Request)

inductive Invocation where
  | node (function : Function) (children : List Invocation)

inductive Domain where
  | legacy
  | withAddress (address : StrKey.Address)

/-- Encode the inner ScAddress of an executable reference. -/
private def encodeReferenceOwner (owner : RuntimeVal) : Except Trap ByteArray :=
  match owner with
  | .address key => .ok (ContractId.encodeAddress (.account key))
  | .contractAddress id => .ok (ContractId.encodeAddress (.contract id))
  | .muxedAccount key id => .ok (writeU32 2 ++ writeBE 8 id.toNat ++ writeBE 32 key.toNat)
  | .muxedContract hash id => .ok (writeU32 5 ++ writeBE 8 id.toNat ++ writeBE 32 hash.toNat)
  | _ => .error (.hostError 8 8)

def encodeExecutable : ContractTtl.Executable → Except Trap ByteArray
  | .wasm hash => .ok (writeU32 0 ++ writeBE 32 hash.toNat)
  | .stellarAsset => .ok (writeU32 1)
  | .externalRef reference => do
    let owner ← encodeReferenceOwner reference.owner
    return writeU32 2 ++ owner ++ encodeOpaque reference.tag

private def encodeValues (values : List RuntimeVal) : ByteArray :=
  ScValEncode.appendVector values (writeU32 values.length)

/-- The host writes both authorization variants of contract creation as CreateV2.
    Inputs are decoded XDR values with validated symbol and collection sizes. -/
def encodeFunction : Function → Except Trap ByteArray
  | .contract address name arguments =>
    .ok (writeU32 0 ++ ContractId.encodeAddress address ++ encodeOpaque name ++ encodeValues arguments)
  | .create request => do
    let executable ← encodeExecutable request.executable
    return writeU32 2 ++ ContractId.encodePreimageBody request.preimage ++ executable ++
      encodeValues request.constructorArgs

mutual
  def appendInvocation : Invocation → ByteArray → Except Trap ByteArray
    | .node function children, buffer => do
      let encoded ← encodeFunction function
      appendInvocations children (buffer ++ encoded ++ writeU32 children.length)
  termination_by invocation _ => sizeOf invocation
  decreasing_by all_goals (simp_wf <;> omega)

  def appendInvocations : List Invocation → ByteArray → Except Trap ByteArray
    | [], buffer => .ok buffer
    | child :: rest, buffer => do
      let next ← appendInvocation child buffer
      appendInvocations rest next
  termination_by children _ => sizeOf children
  decreasing_by all_goals (simp_wf <;> omega)
end

private def commonHeader (discriminant : Nat) (network : ContractId.NetworkId)
    (nonce : BitVec 64) (expiration : UInt32) : ByteArray :=
  writeU32 discriminant ++ ⟨network.toArray⟩ ++ writeBE 8 nonce.toNat ++
    writeU32 expiration.toNat

def header (network : ContractId.NetworkId) (domain : Domain)
    (nonce : BitVec 64) (expiration : UInt32) : ByteArray :=
  match domain with
  | .legacy => commonHeader 9 network nonce expiration
  | .withAddress address => commonHeader 10 network nonce expiration ++ ContractId.encodeAddress address

/-- HashIdPreimage serialization includes the nonce, expiration, and full
    authorized tree. The address is included for AddressV2 and delegated credentials. -/
def preimage (network : ContractId.NetworkId) (domain : Domain)
    (nonce : BitVec 64) (expiration : UInt32) (root : Invocation) : Except Trap ByteArray :=
  appendInvocation root (header network domain nonce expiration)

def digest (network : ContractId.NetworkId) (domain : Domain)
    (nonce : BitVec 64) (expiration : UInt32) (root : Invocation) : Except Trap ByteArray :=
  (preimage network domain nonce expiration root).map Sha256.digest

theorem header_legacy_discriminant (network : ContractId.NetworkId)
    (nonce : BitVec 64) (expiration : UInt32) :
    (header network .legacy nonce expiration).extract 0 4 = writeU32 9 := by
  simp only [header, commonHeader, ByteArray.append_assoc]
  rw [ByteArray.extract_append_eq_left (by simp)]

theorem header_address_discriminant (network : ContractId.NetworkId)
    (address : StrKey.Address) (nonce : BitVec 64) (expiration : UInt32) :
    (header network (.withAddress address) nonce expiration).extract 0 4 = writeU32 10 := by
  simp only [header, commonHeader, ByteArray.append_assoc]
  rw [ByteArray.extract_append_eq_left (by simp)]

theorem header_includes_address (network : ContractId.NetworkId) (address : StrKey.Address)
    (nonce : BitVec 64) (expiration : UInt32) :
    (header network (.withAddress address) nonce expiration).extract 48
      (header network (.withAddress address) nonce expiration).size = ContractId.encodeAddress address := by
  have size : (commonHeader 10 network nonce expiration).size = 48 := by
    simp only [commonHeader, ByteArray.size_append, ScValEncode.write_u32_size, ScValEncode.write_be_size]
    change 4 + network.toArray.size + 8 + 4 = 48
    simp
  exact ByteArray.extract_append_eq_right size.symm ByteArray.size_append

theorem leaf_preimage (network : ContractId.NetworkId) (domain : Domain) (nonce : BitVec 64)
    (expiration : UInt32) (function : Function) (encoded : ByteArray)
    (h : encodeFunction function = .ok encoded) :
    preimage network domain nonce expiration (.node function []) =
      .ok (header network domain nonce expiration ++ encoded ++ writeU32 0) := by
  simp [preimage, appendInvocation, appendInvocations, h, Bind.bind, Except.bind]

theorem digest_size (network : ContractId.NetworkId) (domain : Domain)
    (nonce : BitVec 64) (expiration : UInt32) (root : Invocation) (output : ByteArray)
    (h : digest network domain nonce expiration root = .ok output) : output.size = 32 := by
  unfold digest at h
  cases encoded : preimage network domain nonce expiration root with
  | error trap => simp [Except.map, encoded] at h
  | ok bytes =>
    simp [Except.map, encoded] at h
    subst output
    exact Sha256.digest_size bytes

end SorobanLean.Host.AuthPayload
