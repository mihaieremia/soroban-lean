import SorobanLean.Host.ContractCreation
import SorobanLean.Host.Error
import SorobanLean.Host.ScValEncode
import SorobanLean.Host.Sha256

namespace SorobanLean.Host.AuthPayload

open ScValEncode (writeU32 writeBE encodeOpaque)

inductive Function where
  | contract (address : StrKey.Address) (name : ByteArray) (arguments : List RuntimeVal)
  | create (request : ContractCreation.Request)

inductive Invocation where
  | node (function : Function) (children : List Invocation)

inductive Domain where
  | legacy
  | withAddress (address : StrKey.Address)

private def encodeReferenceOwner : RuntimeVal → Except HostError ByteArray
  | .address key => .ok (ContractId.encodeAddress (.account key))
  | .contractAddress id => .ok (ContractId.encodeAddress (.contract id))
  | .muxedAccount key id => .ok (writeU32 2 ++ writeBE 8 id.toNat ++ writeBE 32 key.toNat)
  | .muxedContract hash id => .ok (writeU32 5 ++ writeBE 8 id.toNat ++ writeBE 32 hash.toNat)
  | _ => .error (.hostError 8 8)

def encodeExecutable : ContractTtl.Executable → Except HostError ByteArray
  | .wasm hash => .ok (writeU32 0 ++ writeBE 32 hash.toNat)
  | .stellarAsset => .ok (writeU32 1)
  | .externalRef reference => do
    return writeU32 2 ++ (← encodeReferenceOwner reference.owner) ++ encodeOpaque reference.tag

private def encodeValues (values : List RuntimeVal) : ByteArray :=
  ScValEncode.appendVector values (writeU32 values.length)

def encodeFunction : Function → Except HostError ByteArray
  | .contract address name arguments =>
    .ok (writeU32 0 ++ ContractId.encodeAddress address ++ encodeOpaque name ++ encodeValues arguments)
  | .create request => do
    let executable ← encodeExecutable request.executable
    return writeU32 2 ++ ContractId.encodePreimageBody request.preimage ++ executable ++
      encodeValues request.constructorArgs

mutual
  def appendInvocation : Invocation → ByteArray → Except HostError ByteArray
    | .node function children, buffer => do
      appendInvocations children (buffer ++ (← encodeFunction function) ++ writeU32 children.length)
  termination_by invocation _ => sizeOf invocation
  decreasing_by all_goals (simp_wf <;> omega)

  def appendInvocations : List Invocation → ByteArray → Except HostError ByteArray
    | [], buffer => .ok buffer
    | child :: rest, buffer => do appendInvocations rest (← appendInvocation child buffer)
  termination_by children _ => sizeOf children
  decreasing_by all_goals (simp_wf <;> omega)
end

private def commonHeader (discriminant : Nat) (network : ContractId.NetworkId)
    (nonce : BitVec 64) (expiration : UInt32) : ByteArray :=
  writeU32 discriminant ++ ⟨network.toArray⟩ ++ writeBE 8 nonce.toNat ++ writeU32 expiration.toNat

def header (network : ContractId.NetworkId) (domain : Domain)
    (nonce : BitVec 64) (expiration : UInt32) : ByteArray :=
  match domain with
  | .legacy => commonHeader 9 network nonce expiration
  | .withAddress address => commonHeader 10 network nonce expiration ++ ContractId.encodeAddress address

def preimage (network : ContractId.NetworkId) (domain : Domain)
    (nonce : BitVec 64) (expiration : UInt32) (root : Invocation) : Except HostError ByteArray :=
  appendInvocation root (header network domain nonce expiration)

def digest (network : ContractId.NetworkId) (domain : Domain)
    (nonce : BitVec 64) (expiration : UInt32) (root : Invocation) : Except HostError ByteArray :=
  (preimage network domain nonce expiration root).map Sha256.digest

theorem header_legacy_discriminant (network : ContractId.NetworkId) (nonce : BitVec 64) (expiration : UInt32) :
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
  | error => simp [Except.map, encoded] at h
  | ok bytes => simp [Except.map, encoded] at h; subst output; exact Sha256.digest_size bytes

end SorobanLean.Host.AuthPayload
