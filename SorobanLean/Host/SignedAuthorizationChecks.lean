import SorobanLean.Host.LinkedLedger

namespace SorobanLean.Host.SignedAuthorizationChecks

open SignedAuthorization
open SorobanLean.Wasm (Trap)

private def runner : StrKey.Address := .account 7
private def other : StrKey.Address := .account 8
private def contract : Auth.ContractId := 99
private def frame (name : String) : SignedAuthorization.Invocation := ⟨contract, name, []⟩
private def tree (name : String) (children : List AuthPayload.Invocation := []) :
    AuthPayload.Invocation := .node (.contract (.contract contract) name.toUTF8 []) children

private def context : Context :=
  ⟨Vector.replicate 32 0, ⟨50, 75⟩, ⟨(), fun _ => some .readWrite, 70, 0⟩⟩

private def grant (address : StrKey.Address) (nonce : BitVec 64) (root : AuthPayload.Invocation)
    (expiration : UInt32 := 50) : Grant :=
  ⟨.address ⟨address, .withAddress, nonce, expiration, .void, none⟩, root⟩

private def verify : Authenticate Nat := fun state _ => .ok { state with effects := state.effects + 1 }

private def reject (trap : Trap) : Authenticate Nat := fun _ _ => .error trap

private def expect (label : String) (test : Bool) : IO Unit :=
  unless test do throw (IO.userError label)

private def unwrap (label : String) : Except Trap α → IO α
  | .error trap => throw (IO.userError s!"{label} failed with {repr trap}")
  | .ok value => pure value

private def returned (result : Except Trap α) (trap : Trap) : Bool :=
  match result with
  | .error actual => actual == trap
  | .ok _ => false

private def start (grants : List Grant) (name : String := "root") : IO (State Nat) :=
  unwrap "start" (State.start 7 grants (fun _ => none) 0 (frame name))

private def checkTree : IO Unit := do
  let initial ← start [grant runner 1 (tree "root" [tree "leaf", tree "leaf"]),
    grant runner 2 (tree "disjoint"), grant other 1 (tree "disjoint")]
  let authorized ← unwrap "authorize root" (authorize context verify initial runner .current)
  let relay := authorized.pushFrame (frame "relay")
  let first ← unwrap "authorize leaf through relay"
    (authorize context (reject .unreachable) (relay.pushFrame (frame "leaf")) runner .current)
  expect "nonce uses minimum temporary TTL"
    (Storage.ttlAt first.nonces (context.nonceContext.slot .temporary ⟨runner, 1⟩) == some 70)
  expect "same tracker authenticates once" (first.effects == 1)
  expect "same frame cannot consume a duplicate sibling"
    (returned (authorize context verify first runner .current) invalidAction)
  let second ← unwrap "authorize second equal sibling"
    (authorize context verify (first.popFrame.pushFrame (frame "leaf")) runner .current)
  expect "both matching siblings are exhausted"
    (returned (authorize context verify (second.popFrame.pushFrame (frame "leaf")) runner .current)
      invalidAction)
  let disjoint := second.popFrame.pushFrame (frame "disjoint")
  expect "active same-address tracker excludes a disjoint root"
    (returned (authorize context verify disjoint runner .current) invalidAction)
  let separate ← unwrap "unrelated address and same nonce"
    (authorize context verify disjoint other .current)
  expect "separate account authenticates independently" (separate.effects == 2)
  let later := separate.popFrame.popFrame.popFrame.pushFrame (frame "disjoint")
  let separateRoot ← unwrap "same-address disjoint root after root exit"
    (authorize context verify later runner .current)
  expect "disjoint tracker waits for root exit" (separateRoot.effects == 3)

private def checkErrors : IO Unit := do
  let expired ← start [grant runner 1 (tree "root") 49,
    grant runner 2 (tree "root")]
  expect "recoverable authentication error precedes expiration"
    (returned (authorize context (reject (.hostError 0 7)) expired runner .current) invalidAction)
  let internal := .hostError 3 7
  expect "fatal authentication errors retain their code"
    (returned (authorize context (reject internal) expired runner .current) internal)
  expect "first matching grant's expiration prevents fallback"
    (returned (authorize context verify expired runner .current) AuthNonce.invalidExpiration)
  let late ← start [grant runner 1 (tree "root") 76]
  expect "expiration at ledger ceiling plus one is rejected"
    (returned (authorize context verify late runner .current) AuthNonce.invalidExpiration)
  let valid ← start [grant runner 1 (tree "root")]
  let committed ← unwrap "verify entry" (authorize context verify valid runner .current)
  let replay := { valid with nonces := committed.nonces }
  expect "replay is rejected in a new authorization scope"
    (returned (authorize context verify replay runner .current) AuthNonce.existingNonce)
  let retry ← unwrap "retry after restoring the savepoint"
    (authorize context verify valid.afterFailedChild runner .current)
  expect "captured state restores authentication effects, verification, and nonce"
    (retry.effects == 1)

private def checkReentry : IO Unit := do
  let initial ← start [grant runner 1 (tree "root" [tree "check_auth"]),
    grant runner 2 (tree "check_auth")]
  let reenter : Authenticate Nat := fun state _ => do
    let child := state.pushFrame (frame "check_auth")
    let nested ← authorize context verify child runner .current
    return nested.popFrame
  let result ← unwrap "nested tracker may authenticate while outer tracker is borrowed"
    (authorize context reenter initial runner .current)
  expect "only the separate tracker was used for nested authentication" (result.effects == 1)
  expect "both nonces are committed"
    ([1, 2].all fun nonce =>
      (result.nonces (context.nonceContext.slot .temporary ⟨runner, nonce⟩)).isSome)
  let onlyOuter ← start [grant runner 1 (tree "root" [tree "check_auth"])]
  expect "a borrowed tracker cannot authenticate itself"
    (returned (authorize context reenter onlyOuter runner .current) invalidAction)

private def checkSource : IO Unit := do
  let initial ← start [⟨.source, tree "root"⟩, grant runner 1 (tree "root")]
  let source ← unwrap "source grant has no credential check" (authorize context (reject .outOfFuel)
    initial runner .current)
  expect "source grant preserves auth effects and nonce" (source.effects == 0 &&
    (source.nonces (context.nonceContext.slot .temporary ⟨runner, 1⟩)).isNone)
  let signed ← unwrap "a second require in the same frame uses the other grant"
    (authorize context verify source runner .current)
  expect "signed grant checked after consuming source grant" (signed.effects == 1)

#eval do
  checkTree
  checkErrors
  checkReentry
  checkSource

private def loadArtifact (path : String) : IO (LinkedLedger.Artifact 30) := do
  let bytes ← IO.FS.readBinFile path
  match Wasm.Contract.load bytes 30 with
  | .ok checked => return LinkedLedger.Artifact.ofLoaded checked
  | .error error => throw (IO.userError s!"{path}: {repr error}")

/-- Exercise the ordinary guest require_auth_for_args import and linked custom
    account authentication through the native differential fixture's modules. -/
def checkLinked (rootPath checkerPath : String) : IO Unit := do
  let rootArtifact ← loadArtifact rootPath
  let checkerArtifact ← loadArtifact checkerPath
  let checker : Auth.ContractId := 100
  let ctx : GuestLedger.Context :=
    { source := 7
      storage := ⟨contract, fun _ => some .readWrite, 70, 70⟩
      ttlContext := ⟨(), fun _ => some .readWrite, 70, 70⟩ }
  let entries := [(ContractTtl.Key.instance contract, ContractTtl.Payload.instance (.wasm rootArtifact.hash)),
    (.instance checker, .instance (.wasm checkerArtifact.hash)),
    (.code rootArtifact.hash, .wasmCode), (.code checkerArtifact.hash, .wasmCode)]
  let contractTtl := entries.foldl (fun store (k, v) =>
    Storage.updateSlot store (ContractTtl.slot k) (some ⟨v, some 70⟩)) (fun _ => none)
  let initial : LinkedLedger.SignedLedger := ⟨{ store := fun _ => none, contractTtl }, fun _ => none⟩
  let address : StrKey.Address := .contract checker
  let key : AuthNonce.Key := ⟨address, 91⟩
  let root := tree "verify"
  let payload ← unwrap "encode expected custom account payload"
    (AuthPayload.digest context.network (.withAddress address) key.nonce 50 root)
  let expectedContext := RuntimeVal.vector [.vector [.symbol "Contract".toUTF8,
    .map [(.symbol "args".toUTF8, .vector []), (.symbol "contract".toUTF8, .contractAddress contract),
      (.symbol "fn_name".toUTF8, .symbol "verify".toUTF8)]]]
  let signature := RuntimeVal.vector [.u32 5, .bytes payload, expectedContext]
  let signed : Grant := ⟨.address ⟨address, .withAddress, key.nonce, 50, signature, none⟩, root⟩
  let check (abort : UInt32) : LinkedLedger.SignedRequest :=
    ⟨contract, "verify", [.contractAddress checker, .u32 (BitVec.ofNat 32 abort.toNat)], [signed]⟩
  let run := LinkedLedger.runSignedExport [rootArtifact, checkerArtifact] ctx context 1000 10
  let (abortResult, unchanged) := Transaction.step run initial (check 1)
  expect "abort after successful custom authentication" (returned abortResult (.hostError 1 6))
  let slot := context.nonceContext.slot .temporary key
  expect "abort rolls back its nonce" (unchanged.nonces slot).isNone
  let (result, committed) ← unwrap "retry via linked guest require_auth_for_args" (run unchanged (check 0))
  expect "verified call returns Void" (result.value == .void)
  expect "successful retry commits nonce" ((committed.nonces slot).isSome)
  expect "replay through linked guest is rejected"
    (returned (run committed (check 0)) AuthNonce.existingNonce)

/-- RFC 8032 test key, signing the address-bound XDR transfer digest. -/
private def checkSac : IO Unit := do
  let signer : BitVec 256 := 0xd75a980182b10ab7d54bfed3c964073a0ee172f3daa62325af021a68f707511a
  let signature : BitVec 512 :=
    0x23063b27e2f7fdc0f0a273937ccc341c4ccab2e7be9c5b2f381477a64b293663b208aefef774736f71109f172d1a07e11fef6e5e45e962e71073b905d7a8d504
  let signedValue := ClassicAccountAuth.Signature.toValue
    ⟨ScValEncode.writeBE 32 signer.toNat, ScValEncode.writeBE 64 signature.toNat⟩
  let ctx : GuestLedger.Context :=
    { source := 7
      time := context.time
      storage := ⟨contract, fun _ => some .readWrite, 70, 70⟩
      ttlContext := ⟨(), fun _ => some .readWrite, 70, 70⟩
      classic := some { footprint := fun _ => some .readWrite, baseReserve := 10 } }
  let contractTtl := Storage.updateSlot (fun _ => none)
    (ContractTtl.slot (.instance contract)) (some ⟨.instance .stellarAsset, some 70⟩)
  let store := (SacMetadata.initialData .native).foldl (fun store (k, v) =>
    Storage.updateSlot store ⟨contract, .instance, k⟩ (some ⟨v, none⟩)) (fun _ => none)
  let classic := (({} : SacClassic.State).putAccount signer
    { balance := 100, masterWeight := 1, mediumThreshold := 1 }).putAccount 8 { balance := 30 }
  let initial : LinkedLedger.SignedLedger := ⟨⟨store, contractTtl, classic⟩, fun _ => none⟩
  let arguments := [RuntimeVal.address signer, .address 8, StellarAsset.intValue 30]
  let root : AuthPayload.Invocation := .node (.contract (.contract contract) "transfer".toUTF8 arguments) []
  let credentials : AddressCredential := ⟨.account signer, .withAddress, 92, 50, .vector [signedValue], none⟩
  let request : LinkedLedger.SignedRequest := ⟨contract, "transfer", arguments, [⟨.address credentials, root⟩]⟩
  let run := LinkedLedger.runSignedExport ([] : LinkedLedger.Registry 30) ctx context 1000 10
  let (invocation, committed) ← unwrap "classic signed SAC transfer" (run initial request)
  expect "signed SAC debit succeeded" ((committed.ledger.classic.accounts signer).map (·.balance) == some 70)
  expect "signed SAC credit succeeded" ((committed.ledger.classic.accounts 8).map (·.balance) == some 60)
  expect "signed SAC emits its transfer event" (invocation.events.size == 1)
  expect "same signed SAC authorization cannot be replayed"
    (returned (run committed request) AuthNonce.existingNonce)

#eval checkSac

def checkCreation (checkerPath driverPath constructorPath : String) : IO Unit := do
  let checkerArtifact ← loadArtifact checkerPath
  let driverArtifact ← loadArtifact driverPath
  let constructorArtifact ← loadArtifact constructorPath
  let checker : BitVec 256 := 100
  let address : StrKey.Address := .contract checker
  let config := context
  let ctx : GuestLedger.Context :=
    { source := 7
      time := config.time
      ledgerInfo := some ⟨30, 50, 0, config.network, 26⟩
      storage := ⟨contract, fun _ => some .readWrite, 70, 70⟩
      ttlContext := ⟨(), fun _ => some .readWrite, 70, 70⟩ }
  let entries := [(ContractTtl.Key.instance contract, ContractTtl.Payload.instance (.wasm driverArtifact.hash)),
    (.instance checker, .instance (.wasm checkerArtifact.hash)),
    (.code driverArtifact.hash, .wasmCode), (.code checkerArtifact.hash, .wasmCode),
    (.code constructorArtifact.hash, .wasmCode)]
  let contractTtl := entries.foldl (fun store (k, v) =>
    Storage.updateSlot store (ContractTtl.slot k) (some ⟨v, some 70⟩)) (fun _ => none)
  let initial : LinkedLedger.SignedLedger := ⟨{ store := fun _ => none, contractTtl }, fun _ => none⟩
  let salt := 1234#256
  let constructorArgs := [RuntimeVal.u32 44]
  let create : ContractCreation.Request := ⟨.fromAddress address salt, .wasm constructorArtifact.hash,
    constructorArgs⟩
  let root := AuthPayload.Invocation.node (.create create) []
  let key : AuthNonce.Key := ⟨address, 91⟩
  let payload ← unwrap "encode signed creation payload"
    (AuthPayload.digest config.network (.withAddress address) key.nonce 50 root)
  let expectedContext := RuntimeVal.vector [.vector [.symbol "CreateContractWithCtorHostFn".toUTF8,
    .map [(.symbol "constructor_args".toUTF8, .vector constructorArgs),
      (.symbol "executable".toUTF8,
        .vector [.symbol "Wasm".toUTF8, .bytes (Int256Codec.u256_val_to_be_bytes constructorArtifact.hash)]),
      (.symbol "salt".toUTF8, .bytes (Int256Codec.u256_val_to_be_bytes salt))]]]
  let signature := RuntimeVal.vector [.u32 5, .bytes payload, expectedContext]
  let signed : Grant := ⟨.address ⟨address, .withAddress, key.nonce, 50, signature, none⟩, root⟩
  let args := [.contractAddress checker,
    .bytes (Int256Codec.u256_val_to_be_bytes constructorArtifact.hash),
    .bytes (Int256Codec.u256_val_to_be_bytes salt)] ++ constructorArgs
  let registry := [checkerArtifact, driverArtifact, constructorArtifact]
  let run := LinkedLedger.runSignedExport registry ctx config 1000 10
  let (abortResult, unchanged) := Transaction.step run initial ⟨contract, "abort_create", args, [signed]⟩
  expect "Wasm abort after signed creation succeeded" (returned abortResult (.hostError 0 43))
  let nonce := config.nonceContext.slot .temporary key
  let created := ContractId.derive config.network create.preimage
  let instanceSlot := ContractTtl.slot (.instance created)
  expect "aborted creation rolls back nonce and staged instance"
    ((unchanged.nonces nonce).isNone && (unchanged.ledger.contractTtl instanceSlot).isNone)
  let (createdInvocation, committed) ← unwrap "retry signed guest CreateContractV2"
    (run unchanged ⟨contract, "new_v2", args, [signed]⟩)
  expect "signed creation returns the derived address" (createdInvocation.value == .contractAddress created)
  expect "constructor event committed along with nonce"
    (createdInvocation.events.size == 1 && (committed.nonces nonce).isSome)
  expect "replayed creation fails before a duplicate instance check"
    (returned (run committed ⟨contract, "new_v2", args, [signed]⟩) AuthNonce.existingNonce)
  let (direct, _) ← unwrap "decoded signed CreateContractV2"
    (LinkedLedger.runSignedCreation registry ctx config 1000 10 initial create [signed])
  expect "decoded and guest deployment agree" (direct.value == createdInvocation.value)

end SorobanLean.Host.SignedAuthorizationChecks

def main (args : List String) : IO Unit :=
  match args with
  | [root, checker] => SorobanLean.Host.SignedAuthorizationChecks.checkLinked root checker
  | [root, checker, driver, constructor] => do
    SorobanLean.Host.SignedAuthorizationChecks.checkLinked root checker
    SorobanLean.Host.SignedAuthorizationChecks.checkCreation checker driver constructor
  | _ => throw (IO.userError "expected root and checker Wasm paths, optionally driver and constructor paths")
