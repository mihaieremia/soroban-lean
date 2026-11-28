import SorobanLean.Host.AuthNonce
import SorobanLean.Host.AuthPayload
import SorobanLean.Host.ClassicAccountAuth

namespace SorobanLean.Host.SignedAuthVectors

open SorobanLean.Wasm (Trap)

private def fixture : String :=
  include_str "../../tools/signed-auth-vectors/vectors.txt"

private def nibble (char : UInt8) : Option Nat :=
  if char >= 48 && char <= 57 then some (char.toNat - 48)
  else if char >= 97 && char <= 102 then some (char.toNat - 87)
  else none

private def parseHex : List UInt8 → ByteArray → Option ByteArray
  | [], bytes => some bytes
  | high :: low :: rest, bytes => do
    let high ← nibble high
    let low ← nibble low
    parseHex rest (bytes.push (UInt8.ofNat (16 * high + low)))
  | [_], _ => none

private def require (condition : Bool) (label : String) : IO Unit :=
  unless condition do throw (IO.userError label)

private def fromExcept (label : String) : Except Trap α → IO α
  | .ok value => pure value
  | .error trap => throw (IO.userError s!"{label}: {repr trap}")

private def hasTrap (expected : Trap) : Except Trap α → Bool
  | .error actual => decide (actual = expected)
  | .ok _ => false

private def signer : SacClassic.AccountId :=
  0xd75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a#256

private def network : ContractId.NetworkId := Vector.ofFn fun index => UInt8.ofNat index.val
private def nonce : BitVec 64 := -(0x0102030405060708#64)
private def expiration : UInt32 := 0x01020304

private def contract (address : BitVec 256) (name : String) (args : List RuntimeVal)
    (children : List AuthPayload.Invocation) : AuthPayload.Invocation :=
  .node (.contract (.contract address) name.toUTF8 args) children

private def invocation : AuthPayload.Invocation :=
  let request : ContractCreation.Request :=
    { preimage := .fromAddress (.account signer) 0x7f#256
      executable := .externalRef ⟨.contractAddress 0x44#256, "ref-7".toUTF8⟩
      constructorArgs := [.i64 (-(5#64)), .bytes ⟨#[0, 0xfe, 1]⟩] }
  contract 0x11#256 "transfer" [.u32 0x12345678#32, .symbol "ready".toUTF8]
    [contract 0x22#256 "relay" [.bool true] [.node (.create request) []],
     contract 0x33#256 "finish" [] []]

private def checkPayload (domain : AuthPayload.Domain) (expectedBytes expectedDigest : ByteArray) :
    IO ByteArray := do
  let bytes ← fromExcept "encode preimage" (AuthPayload.preimage network domain nonce expiration invocation)
  require (bytes == expectedBytes) "XDR preimage differs from stellar-xdr 30.0.0"
  let digest ← fromExcept "hash preimage" (AuthPayload.digest network domain nonce expiration invocation)
  require (digest == expectedDigest) "payload digest differs from Rust SHA-256"
  return digest

private def checkClassic (payload otherDomain : ByteArray)
    (master secondary unknown : ClassicAccountAuth.Signature) : IO Unit := do
  let account : SacClassic.Account :=
    { balance := 0
      masterWeight := 1
      mediumThreshold := 3
      ed25519Signers := [(secondary.signer, 2)] }
  let ctx : SacClassic.Context :=
    { footprint := fun key => if key = .account signer then some .readOnly else none }
  let state := SacClassic.State.putAccount {} signer account
  let check (records : List ClassicAccountAuth.Signature) :=
    ClassicAccountAuth.check ctx state signer payload (.vector (records.map (·.toValue)))
  let authError := ClassicAccountAuth.authenticationError

  require (master.signer == signer) "RFC 8032 TEST 1 public key"
  let _ ← fromExcept "known signers meet medium threshold" (check [secondary, master])
  require (hasTrap authError (check [secondary])) "insufficient signer weight"
  require (hasTrap authError (check [secondary, secondary, master])) "duplicate signer"
  require (hasTrap authError (check [master, secondary])) "signers out of order"
  require (hasTrap authError (check [secondary, master, unknown])) "unknown signer"
  let wrongDomain := ClassicAccountAuth.check ctx state signer otherDomain
    (.vector [secondary.toValue, master.toValue])
  require (hasTrap GuestEd25519.invalidInput wrongDomain) "signature for the other domain"

private def checkNonce : IO Unit := do
  let key : AuthNonce.Key := ⟨.account signer, nonce⟩
  let ctx : AuthNonce.Context := ⟨(), fun _ => some .readWrite, expiration + 5, 0⟩
  let state : AuthNonce.State := fun _ => none
  let time : Storage.LedgerTime := ⟨expiration, expiration + 10⟩
  let slot := ctx.slot .temporary key
  let used ← fromExcept "consume at expiration ledger" (AuthNonce.consume ctx time state key expiration)
  require (Storage.ttlAt used slot == some (expiration + 5)) "minimum temporary TTL"
  let longer ← fromExcept "consume at ledger lifetime ceiling"
    (AuthNonce.consume ctx time state key time.maxLiveUntil)
  require (Storage.ttlAt longer slot == some time.maxLiveUntil) "expiration extends the nonce TTL"
  require (Storage.ttlAt used (ctx.slot .persistent key) == none) "nonce is temporary"
  require (hasTrap AuthNonce.existingNonce (AuthNonce.consume ctx time used key expiration)) "nonce replay"
  require (hasTrap AuthNonce.invalidExpiration (AuthNonce.consume ctx time state key (expiration - 1)))
    "expired signature"
  require (hasTrap AuthNonce.invalidExpiration (AuthNonce.consume ctx time state key (time.maxLiveUntil + 1)))
    "expiration past the ledger lifetime ceiling"

private def checkVectors : IO Unit := do
  let some [legacyBytes, legacyDigest, addressBytes, addressDigest,
      masterKey, masterSig, secondaryKey, secondarySig, unknownKey, unknownSig] :=
    ((fixture.trimAscii.toString.splitOn "\n").mapM fun line =>
      parseHex line.toUTF8.data.toList ByteArray.empty)
    | throw (IO.userError "invalid signed-auth vectors")
  let legacy ← checkPayload .legacy legacyBytes legacyDigest
  let withAddress ← checkPayload (.withAddress (.account signer)) addressBytes addressDigest
  checkClassic withAddress legacy ⟨masterKey, masterSig⟩ ⟨secondaryKey, secondarySig⟩ ⟨unknownKey, unknownSig⟩
  checkNonce

#eval checkVectors

end SorobanLean.Host.SignedAuthVectors
