import SorobanLean.Host.StellarAsset
import SorobanLean.OpenZeppelin.FungibleToken
import SorobanLean.SDK.Address
import SorobanLean.SDK.Events
import SorobanLean.SDK.Storage
import SorobanLean.ProofAudit

/-!
# OpenZeppelin Stellar `0.8.0` NonFungibleToken Model (`Base` + `sequential` + `Burnable` + `Enumerable`)

Formal host-storage model of `stellar-tokens` `0.8.0` `non_fungible` (including real-world
controller-gated privileged burns such as `PositionNft::burn`) over `LedgerState.Context` and
`LedgerState.State`:
- `.persistent`: `Owner(tokenId : UInt32)` (`StellarAsset.Address`),
  `Balance(owner : StellarAsset.Address)` (`UInt32`, default `0`)
- `.temporary`: `Approval(tokenId : UInt32)` (`ApprovalData`),
  `ApprovalForAll(owner, operator)` (`UInt32` `liveUntilLedger`)
- `.instance`: `TokenIdCounter` (`UInt32`, default `0`), `TotalSupply` (`UInt32`, default `0`),
  `Metadata` (`Metadata`)
-/

namespace SorobanLean.OpenZeppelin.NonFungibleToken

open SorobanLean.Host
open SorobanLean.SDK
open SacContractBalance (checkField)
open FungibleToken (address_value_injective ofSdkStorageError)

/-! ## Constants & Contract Error Codes (`stellar-tokens` `0.8.0` `NonFungibleTokenError`) -/

def maxBaseUriLen : Nat := 200
def maxNameLen : Nat := 40
def maxSymbolLen : Nat := 10

def nonExistentToken : HostError := .contractError 200
def incorrectOwner : HostError := .contractError 201
def insufficientApproval : HostError := .contractError 202
def invalidApprover : HostError := .contractError 203
def invalidLiveUntilLedger : HostError := .contractError 204
def mathOverflow : HostError := .contractError 205
def tokenIdsDepleted : HostError := .contractError 206
def invalidAmount : HostError := .contractError 207
def tokenNotFoundInOwnerList : HostError := .contractError 208
def tokenNotFoundInGlobalList : HostError := .contractError 209
def unsetMetadata : HostError := .contractError 210
def baseUriMaxLenExceeded : HostError := .contractError 211
def nameMaxLenExceeded : HostError := .contractError 213
def symbolMaxLenExceeded : HostError := .contractError 214
/-- Caller-level uniqueness guard required by `Base::mint_with_id` (`storage.rs:738-741`). -/
def tokenAlreadyMinted : HostError := .contractError 215

/-! ## Storage Data Structures, Keys, and Codecs -/

structure ApprovalData where
  approved : StellarAsset.Address
  liveUntilLedger : UInt32
  deriving DecidableEq

structure Metadata where
  baseUri : ByteArray
  name : ByteArray
  symbol : ByteArray
  deriving DecidableEq

def ownerKey (tokenId : UInt32) : RuntimeVal :=
  .vector [.symbol "Owner".toUTF8, .u32 tokenId.toBitVec]

def balanceKey (owner : StellarAsset.Address) : RuntimeVal :=
  .vector [.symbol "Balance".toUTF8, owner.value]

def approvalKey (tokenId : UInt32) : RuntimeVal :=
  .vector [.symbol "Approval".toUTF8, .u32 tokenId.toBitVec]

def approvalForAllKey (owner operator : StellarAsset.Address) : RuntimeVal :=
  .vector [.symbol "ApprovalForAll".toUTF8, owner.value, operator.value]

def tokenIdCounterKey : RuntimeVal := .vector [.symbol "TokenIdCounter".toUTF8]

def totalSupplyKey : RuntimeVal := .vector [.symbol "TotalSupply".toUTF8]

def metadataKey : RuntimeVal := .vector [.symbol "Metadata".toUTF8]

theorem ownerKey_injective {t₁ t₂ : UInt32} (h : ownerKey t₁ = ownerKey t₂) : t₁ = t₂ := by
  cases t₁; cases t₂
  simpa [ownerKey] using h

theorem balanceKey_injective {a b : StellarAsset.Address} (h : balanceKey a = balanceKey b) :
    a = b := by
  simp only [balanceKey, RuntimeVal.vector.injEq, List.cons.injEq, and_true, true_and] at h
  exact address_value_injective h

theorem approvalKey_injective {t₁ t₂ : UInt32} (h : approvalKey t₁ = approvalKey t₂) : t₁ = t₂ := by
  cases t₁; cases t₂
  simpa [approvalKey] using h

theorem ownerKey_ne_balanceKey (t : UInt32) (a : StellarAsset.Address) :
    ownerKey t ≠ balanceKey a := by
  intro h
  have hNe : "Owner".toByteArray ≠ "Balance".toByteArray := by decide
  simp [ownerKey, balanceKey] at h
  exact hNe h.1

theorem tokenIdCounterKey_ne_totalSupplyKey : tokenIdCounterKey ≠ totalSupplyKey := by
  intro h
  have hNe : "TokenIdCounter".toByteArray ≠ "TotalSupply".toByteArray := by decide
  simp [tokenIdCounterKey, totalSupplyKey] at h
  exact hNe h

theorem approvalKey_ne_approvalForAllKey (t : UInt32) (o op : StellarAsset.Address) :
    approvalKey t ≠ approvalForAllKey o op := by
  intro h
  have hNe : "Approval".toByteArray ≠ "ApprovalForAll".toByteArray := by decide
  simp [approvalKey, approvalForAllKey] at h

theorem approvalSlot_ne_nonceSlot (ctx : LedgerState.StorageContext)
    (tokenId : UInt32) (key : AuthNonce.Key) :
    ctx.slot .temporary (approvalKey tokenId) ≠ LedgerState.nonceSlot key := by
  intro h
  have hKey := congrArg Host.Storage.Slot.key h
  simp [Host.Storage.Context.slot, approvalKey, LedgerState.nonceSlot,
    LedgerState.nonceKeyVal] at hKey

theorem approvalForAllSlot_ne_nonceSlot (ctx : LedgerState.StorageContext)
    (owner operator : StellarAsset.Address) (key : AuthNonce.Key) :
    ctx.slot .temporary (approvalForAllKey owner operator) ≠ LedgerState.nonceSlot key := by
  intro h
  have hNe : "ApprovalForAll".toByteArray ≠ "LedgerKeyNonce".toByteArray := by decide
  have hKey := congrArg Host.Storage.Slot.key h
  simp [Host.Storage.Context.slot, approvalForAllKey, LedgerState.nonceSlot,
    LedgerState.nonceKeyVal] at hKey
  exact hNe hKey.1

def encodeU32 (v : UInt32) : RuntimeVal := .u32 v.toBitVec

def decodeU32 : RuntimeVal → Except HostError UInt32
  | .u32 bits => .ok (UInt32.ofBitVec bits)
  | _ => .error HostError.unexpectedType

@[simp] theorem decodeU32_encodeU32 (v : UInt32) : decodeU32 (encodeU32 v) = .ok v := by
  cases v; rfl

@[simp] theorem decodeAddress_encodeAddress (a : StellarAsset.Address) :
    StellarAsset.address a.value = .ok a := by
  cases a <;> rfl

def encodeApprovalData (d : ApprovalData) : RuntimeVal :=
  .map [(.symbol "approved".toUTF8, d.approved.value),
    (.symbol "live_until_ledger".toUTF8, encodeU32 d.liveUntilLedger)]

def decodeApprovalData (raw : RuntimeVal) : Except HostError ApprovalData := do
  let .map fields := raw | throw HostError.unexpectedType
  let [(a, appRaw), (b, expRaw)] := fields | throw (.hostError 4 9)
  checkField "approved" a
  checkField "live_until_ledger" b
  let app ← StellarAsset.address appRaw
  let exp ← decodeU32 expRaw
  return ⟨app, exp⟩

@[simp] theorem decodeApprovalData_encode (d : ApprovalData) :
    decodeApprovalData (encodeApprovalData d) = .ok d := by
  cases d
  simp [encodeApprovalData, decodeApprovalData, checkField, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

def encodeMetadata (m : Metadata) : RuntimeVal :=
  .map [(.symbol "base_uri".toUTF8, .string m.baseUri),
    (.symbol "name".toUTF8, .string m.name),
    (.symbol "symbol".toUTF8, .string m.symbol)]

def decodeMetadata (raw : RuntimeVal) : Except HostError Metadata := do
  let .map fields := raw | throw HostError.unexpectedType
  let [(bKey, bVal), (nKey, nVal), (sKey, sVal)] := fields | throw (.hostError 4 9)
  checkField "base_uri" bKey
  checkField "name" nKey
  checkField "symbol" sKey
  let .string b := bVal | throw HostError.unexpectedType
  let .string n := nVal | throw HostError.unexpectedType
  let .string s := sVal | throw HostError.unexpectedType
  return ⟨b, n, s⟩

@[simp] theorem decodeMetadata_encode (m : Metadata) :
    decodeMetadata (encodeMetadata m) = .ok m := by
  cases m
  simp [encodeMetadata, decodeMetadata, checkField, Bind.bind, Except.bind, Pure.pure, Except.pure]

def ownerCodec : SDK.Storage.Codec UInt32 RuntimeVal StellarAsset.Address RuntimeVal HostError where
  encodeKey := ownerKey
  encodeValue a := a.value
  decodeValue := StellarAsset.address

def balanceCodec : SDK.Storage.Codec StellarAsset.Address RuntimeVal UInt32 RuntimeVal HostError where
  encodeKey := balanceKey
  encodeValue := encodeU32
  decodeValue := decodeU32

def approvalCodec : SDK.Storage.Codec UInt32 RuntimeVal ApprovalData RuntimeVal HostError where
  encodeKey := approvalKey
  encodeValue := encodeApprovalData
  decodeValue := decodeApprovalData

def approvalForAllCodec :
    SDK.Storage.Codec (StellarAsset.Address × StellarAsset.Address) RuntimeVal UInt32
      RuntimeVal HostError where
  encodeKey p := approvalForAllKey p.1 p.2
  encodeValue := encodeU32
  decodeValue := decodeU32

def tokenIdCounterCodec : SDK.Storage.Codec Unit RuntimeVal UInt32 RuntimeVal HostError where
  encodeKey _ := tokenIdCounterKey
  encodeValue := encodeU32
  decodeValue := decodeU32

def totalSupplyCodec : SDK.Storage.Codec Unit RuntimeVal UInt32 RuntimeVal HostError where
  encodeKey _ := totalSupplyKey
  encodeValue := encodeU32
  decodeValue := decodeU32

def metadataCodec : SDK.Storage.Codec Unit RuntimeVal Metadata RuntimeVal HostError where
  encodeKey _ := metadataKey
  encodeValue := encodeMetadata
  decodeValue := decodeMetadata

/-! ## Decoded Store Projections -/

def ownerOfSlot (contractId : Auth.ContractId) (store : LedgerState.Store)
    (tokenId : UInt32) : Option StellarAsset.Address :=
  match Host.Storage.valueAt store ⟨contractId, .persistent, ownerKey tokenId⟩ with
  | some raw =>
    match StellarAsset.address raw with
    | .ok addr => some addr
    | .error _ => none
  | none => none

def nftBalOf (contractId : Auth.ContractId) (store : LedgerState.Store)
    (owner : StellarAsset.Address) : UInt32 :=
  match Host.Storage.valueAt store ⟨contractId, .persistent, balanceKey owner⟩ with
  | some raw =>
    match decodeU32 raw with
    | .ok v => v
    | .error _ => 0
  | none => 0

def activeApproval (time : Host.Storage.LedgerTime) : Option ApprovalData → Option StellarAsset.Address
  | none => none
  | some d => if d.liveUntilLedger < time.sequence then none else some d.approved

def approvalEntryOf (contractId : Auth.ContractId) (time : Host.Storage.LedgerTime)
    (store : LedgerState.Store) (tokenId : UInt32) : Option StellarAsset.Address :=
  match Host.Storage.valueAt store ⟨contractId, .temporary, approvalKey tokenId⟩ with
  | some raw =>
    match decodeApprovalData raw with
    | .ok d => activeApproval time (some d)
    | .error _ => none
  | none => none

def counterOf (contractId : Auth.ContractId) (store : LedgerState.Store) : UInt32 :=
  match Host.Storage.valueAt store ⟨contractId, .instance, tokenIdCounterKey⟩ with
  | some raw =>
    match decodeU32 raw with
    | .ok v => v
    | .error _ => 0
  | none => 0

def nftSupplyOf (contractId : Auth.ContractId) (store : LedgerState.Store) : UInt32 :=
  match Host.Storage.valueAt store ⟨contractId, .instance, totalSupplyKey⟩ with
  | some raw =>
    match decodeU32 raw with
    | .ok v => v
    | .error _ => 0
  | none => 0

theorem ownerOfSlot_congr {contractId : Auth.ContractId} {s₁ s₂ : LedgerState.Store} {t : UInt32}
    (h : s₁ ⟨contractId, .persistent, ownerKey t⟩ = s₂ ⟨contractId, .persistent, ownerKey t⟩) :
    ownerOfSlot contractId s₁ t = ownerOfSlot contractId s₂ t := by
  simp [ownerOfSlot, Host.Storage.valueAt, h]

theorem nftBalOf_congr {contractId : Auth.ContractId} {s₁ s₂ : LedgerState.Store}
    {a : StellarAsset.Address}
    (h : s₁ ⟨contractId, .persistent, balanceKey a⟩ = s₂ ⟨contractId, .persistent, balanceKey a⟩) :
    nftBalOf contractId s₁ a = nftBalOf contractId s₂ a := by
  simp [nftBalOf, Host.Storage.valueAt, h]

theorem approvalEntryOf_congr {contractId : Auth.ContractId} {time : Host.Storage.LedgerTime}
    {s₁ s₂ : LedgerState.Store} {t : UInt32}
    (h : s₁ ⟨contractId, .temporary, approvalKey t⟩ = s₂ ⟨contractId, .temporary, approvalKey t⟩) :
    approvalEntryOf contractId time s₁ t = approvalEntryOf contractId time s₂ t := by
  simp [approvalEntryOf, Host.Storage.valueAt, h]

theorem counterOf_congr {contractId : Auth.ContractId} {s₁ s₂ : LedgerState.Store}
    (h : s₁ ⟨contractId, .instance, tokenIdCounterKey⟩ =
         s₂ ⟨contractId, .instance, tokenIdCounterKey⟩) :
    counterOf contractId s₁ = counterOf contractId s₂ := by
  simp [counterOf, Host.Storage.valueAt, h]

theorem nftSupplyOf_congr {contractId : Auth.ContractId} {s₁ s₂ : LedgerState.Store}
    (h : s₁ ⟨contractId, .instance, totalSupplyKey⟩ = s₂ ⟨contractId, .instance, totalSupplyKey⟩) :
    nftSupplyOf contractId s₁ = nftSupplyOf contractId s₂ := by
  simp [nftSupplyOf, Host.Storage.valueAt, h]

/-! ## OpenZeppelin `0.8.0` NFT Queries & State Transitions -/

def ownerOf (ctx : LedgerState.Context) (state : LedgerState.State)
    (tokenId : UInt32) : Except HostError StellarAsset.Address := do
  let opt ← (SDK.Storage.get ctx.storage state.store .persistent ownerCodec tokenId).mapError
    ofSdkStorageError
  match opt with
  | some owner => return owner
  | none => throw nonExistentToken

def balance (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner : StellarAsset.Address) : Except HostError UInt32 := do
  let opt ← (SDK.Storage.get ctx.storage state.store .persistent balanceCodec owner).mapError
    ofSdkStorageError
  return opt.getD 0

def totalSupply (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except HostError UInt32 := do
  let opt ← (SDK.Storage.get ctx.storage state.store .instance totalSupplyCodec ()).mapError
    ofSdkStorageError
  return opt.getD 0

def nextTokenId (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except HostError UInt32 := do
  let opt ← (SDK.Storage.get ctx.storage state.store .instance tokenIdCounterCodec ()).mapError
    ofSdkStorageError
  return opt.getD 0

def getApprovalEntry (ctx : LedgerState.Context) (state : LedgerState.State)
    (tokenId : UInt32) : Except HostError (Option StellarAsset.Address) := do
  let opt ← (SDK.Storage.get ctx.storage state.store .temporary approvalCodec tokenId).mapError
    ofSdkStorageError
  return activeApproval ctx.time opt

def getApproved (ctx : LedgerState.Context) (state : LedgerState.State)
    (tokenId : UInt32) : Except HostError (Option StellarAsset.Address) := do
  let _ ← ownerOf ctx state tokenId
  getApprovalEntry ctx state tokenId

def isApprovedForAll (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner operator : StellarAsset.Address) : Except HostError Bool := do
  let opt ← (SDK.Storage.get ctx.storage state.store .temporary approvalForAllCodec
    (owner, operator)).mapError ofSdkStorageError
  match opt with
  | none => return false
  | some liveUntil => return !(liveUntil < ctx.time.sequence)

def isAuthorizedSpender (ctx : LedgerState.Context) (state : LedgerState.State)
    (spender owner : StellarAsset.Address) (tokenId : UInt32) : Except HostError Bool := do
  let approved ← getApproved ctx state tokenId
  let forAll ← isApprovedForAll ctx state owner spender
  return (spender == owner) || (approved == some spender) || forAll

def checkSpenderApproval (ctx : LedgerState.Context) (state : LedgerState.State)
    (spender owner : StellarAsset.Address) (tokenId : UInt32) : Except HostError Unit := do
  unless ← isAuthorizedSpender ctx state spender owner tokenId do
    throw insufficientApproval

def setMetadata (ctx : LedgerState.Context) (state : LedgerState.State)
    (baseUri name symbol : ByteArray) : Except HostError LedgerState.State := do
  if maxBaseUriLen < baseUri.size then throw baseUriMaxLenExceeded
  if maxNameLen < name.size then throw nameMaxLenExceeded
  if maxSymbolLen < symbol.size then throw symbolMaxLenExceeded
  let store ← (SDK.Storage.set ctx.storage state.store .instance metadataCodec ()
    ⟨baseUri, name, symbol⟩).mapError HostError.ofStorageError
  return { state with store }

def getMetadata (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except HostError Metadata := do
  let opt ← (SDK.Storage.get ctx.storage state.store .instance metadataCodec ()).mapError
    ofSdkStorageError
  match opt with
  | some m => return m
  | none => throw unsetMetadata

def approve (ctx : LedgerState.Context) (state : LedgerState.State)
    (approver approved : StellarAsset.Address) (tokenId : UInt32) (liveUntilLedger : UInt32) :
    Except HostError LedgerState.State := do
  let authed ← LedgerState.authorizeAddress ctx state approver.toStrKey
  let owner ← ownerOf ctx authed tokenId
  let forAll ← isApprovedForAll ctx authed owner approver
  if approver != owner && !forAll then throw invalidApprover
  let store ←
    if liveUntilLedger == 0 then
      (SDK.Storage.remove ctx.storage authed.store .temporary approvalCodec tokenId).mapError
        HostError.ofStorageError
    else do
      if ctx.time.maxLiveUntil < liveUntilLedger || liveUntilLedger < ctx.time.sequence then
        throw invalidLiveUntilLedger
      (SDK.Storage.set ctx.storage authed.store .temporary approvalCodec tokenId
        ⟨approved, liveUntilLedger⟩).mapError HostError.ofStorageError
  let events := SDK.Events.publish authed.events ctx.contractId
    [.symbol "approve".toUTF8, approver.value, encodeU32 tokenId]
    (.vector [approved.value, encodeU32 liveUntilLedger])
  return { authed with store, events }

def approveForAll (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner operator : StellarAsset.Address) (liveUntilLedger : UInt32) :
    Except HostError LedgerState.State := do
  let authed ← LedgerState.authorizeAddress ctx state owner.toStrKey
  let store ←
    if liveUntilLedger == 0 then
      (SDK.Storage.remove ctx.storage authed.store .temporary approvalForAllCodec
        (owner, operator)).mapError HostError.ofStorageError
    else do
      if ctx.time.maxLiveUntil < liveUntilLedger || liveUntilLedger < ctx.time.sequence then
        throw invalidLiveUntilLedger
      (SDK.Storage.set ctx.storage authed.store .temporary approvalForAllCodec
        (owner, operator) liveUntilLedger).mapError HostError.ofStorageError
  let events := SDK.Events.publish authed.events ctx.contractId
    [.symbol "approve_for_all".toUTF8, owner.value]
    (.vector [operator.value, encodeU32 liveUntilLedger])
  return { authed with store, events }

def increaseBalance (ctx : LedgerState.Context) (state : LedgerState.State)
    (toAddr : StellarAsset.Address) (amount : UInt32 := 1) :
    Except HostError LedgerState.State := do
  let cur ← balance ctx state toAddr
  if 2 ^ 32 ≤ cur.toNat + amount.toNat then throw mathOverflow
  let nextBal := UInt32.ofNat (cur.toNat + amount.toNat)
  let store ← (SDK.Storage.set ctx.storage state.store .persistent balanceCodec
    toAddr nextBal).mapError HostError.ofStorageError
  return { state with store }

def decreaseBalance (ctx : LedgerState.Context) (state : LedgerState.State)
    (fromAddr : StellarAsset.Address) (amount : UInt32 := 1) :
    Except HostError LedgerState.State := do
  let cur ← balance ctx state fromAddr
  if cur.toNat < amount.toNat then throw mathOverflow
  let nextBal := UInt32.ofNat (cur.toNat - amount.toNat)
  let store ← (SDK.Storage.set ctx.storage state.store .persistent balanceCodec
    fromAddr nextBal).mapError HostError.ofStorageError
  return { state with store }

def incrementTotalSupply (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except HostError (UInt32 × LedgerState.State) := do
  let sup ← totalSupply ctx state
  if 2 ^ 32 ≤ sup.toNat + 1 then throw tokenIdsDepleted
  let nextSup := UInt32.ofNat (sup.toNat + 1)
  let store ← (SDK.Storage.set ctx.storage state.store .instance totalSupplyCodec
    () nextSup).mapError HostError.ofStorageError
  return (sup, { state with store })

def decrementTotalSupply (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except HostError (UInt32 × LedgerState.State) := do
  let sup ← totalSupply ctx state
  if sup.toNat < 1 then throw mathOverflow
  let nextSup := UInt32.ofNat (sup.toNat - 1)
  let store ← (SDK.Storage.set ctx.storage state.store .instance totalSupplyCodec
    () nextSup).mapError HostError.ofStorageError
  return (nextSup, { state with store })

private def debitAndClearApproval (ctx : LedgerState.Context) (state : LedgerState.State)
    (fromAddr : StellarAsset.Address) (tokenId : UInt32) :
    Except HostError LedgerState.State := do
  let owner ← ownerOf ctx state tokenId
  if owner != fromAddr then throw incorrectOwner
  let s1 ← decreaseBalance ctx state fromAddr 1
  let store ← (SDK.Storage.remove ctx.storage s1.store .temporary approvalCodec tokenId).mapError
    HostError.ofStorageError
  return { s1 with store }

private def creditAndSetOwner (ctx : LedgerState.Context) (state : LedgerState.State)
    (toAddr : StellarAsset.Address) (tokenId : UInt32) :
    Except HostError LedgerState.State := do
  let s1 ← increaseBalance ctx state toAddr 1
  let store ← (SDK.Storage.set ctx.storage s1.store .persistent ownerCodec tokenId toAddr).mapError
    HostError.ofStorageError
  return { s1 with store }

private def removeOwner (ctx : LedgerState.Context) (state : LedgerState.State)
    (tokenId : UInt32) : Except HostError LedgerState.State := do
  let store ← (SDK.Storage.remove ctx.storage state.store .persistent ownerCodec tokenId).mapError
    HostError.ofStorageError
  return { state with store }

/-- `Base::update` (`stellar-tokens-0.8.0/src/non_fungible/storage.rs:432-460`). -/
def updateCore (ctx : LedgerState.Context) (state : LedgerState.State)
    (fromOpt toOpt : Option StellarAsset.Address) (tokenId : UInt32) :
    Except HostError LedgerState.State := do
  let mid ← match fromOpt with
    | none => pure state
    | some fromAddr => debitAndClearApproval ctx state fromAddr tokenId
  match toOpt with
  | some toAddr => creditAndSetOwner ctx mid toAddr tokenId
  | none => removeOwner ctx mid tokenId

def transfer (ctx : LedgerState.Context) (state : LedgerState.State)
    (fromAddr toAddr : StellarAsset.Address) (tokenId : UInt32) :
    Except HostError LedgerState.State := do
  let authed ← LedgerState.authorizeAddress ctx state fromAddr.toStrKey
  let updated ← updateCore ctx authed (some fromAddr) (some toAddr) tokenId
  let events := SDK.Events.publish updated.events ctx.contractId
    [.symbol "transfer".toUTF8, fromAddr.value, toAddr.value] (encodeU32 tokenId)
  return { updated with events }

def transferFrom (ctx : LedgerState.Context) (state : LedgerState.State)
    (spender fromAddr toAddr : StellarAsset.Address) (tokenId : UInt32) :
    Except HostError LedgerState.State := do
  let authed ← LedgerState.authorizeAddress ctx state spender.toStrKey
  checkSpenderApproval ctx authed spender fromAddr tokenId
  let updated ← updateCore ctx authed (some fromAddr) (some toAddr) tokenId
  let events := SDK.Events.publish updated.events ctx.contractId
    [.symbol "transfer".toUTF8, fromAddr.value, toAddr.value] (encodeU32 tokenId)
  return { updated with events }

def incrementTokenId (ctx : LedgerState.Context) (state : LedgerState.State)
    (amount : UInt32 := 1) : Except HostError (UInt32 × LedgerState.State) := do
  let currentId ← nextTokenId ctx state
  if 2 ^ 32 ≤ currentId.toNat + amount.toNat then throw tokenIdsDepleted
  let nextId := UInt32.ofNat (currentId.toNat + amount.toNat)
  let store ← (SDK.Storage.set ctx.storage state.store .instance tokenIdCounterCodec
    () nextId).mapError HostError.ofStorageError
  return (currentId, { state with store })

def mintWithId (ctx : LedgerState.Context) (state : LedgerState.State)
    (toAddr : StellarAsset.Address) (tokenId : UInt32) :
    Except HostError LedgerState.State := do
  let alreadyMinted ←
    (SDK.Storage.has ctx.storage state.store .persistent ownerCodec tokenId).mapError
      HostError.ofStorageError
  if alreadyMinted then throw tokenAlreadyMinted
  let s1 ← updateCore ctx state none (some toAddr) tokenId
  let (_, s2) ← incrementTotalSupply ctx s1
  let events := SDK.Events.publish s2.events ctx.contractId
    [.symbol "mint".toUTF8, toAddr.value] (encodeU32 tokenId)
  return { s2 with events }

def sequentialMint (ctx : LedgerState.Context) (state : LedgerState.State)
    (toAddr : StellarAsset.Address) : Except HostError (UInt32 × LedgerState.State) := do
  let (tokenId, s1) ← incrementTokenId ctx state 1
  let s2 ← mintWithId ctx s1 toAddr tokenId
  return (tokenId, s2)

def burn (ctx : LedgerState.Context) (state : LedgerState.State)
    (fromAddr : StellarAsset.Address) (tokenId : UInt32) :
    Except HostError LedgerState.State := do
  let authed ← LedgerState.authorizeAddress ctx state fromAddr.toStrKey
  let s1 ← updateCore ctx authed (some fromAddr) none tokenId
  let (_, s2) ← decrementTotalSupply ctx s1
  let events := SDK.Events.publish s2.events ctx.contractId
    [.symbol "burn".toUTF8, fromAddr.value] (encodeU32 tokenId)
  return { s2 with events }

def burnFrom (ctx : LedgerState.Context) (state : LedgerState.State)
    (spender fromAddr : StellarAsset.Address) (tokenId : UInt32) :
    Except HostError LedgerState.State := do
  let authed ← LedgerState.authorizeAddress ctx state spender.toStrKey
  checkSpenderApproval ctx authed spender fromAddr tokenId
  let s1 ← updateCore ctx authed (some fromAddr) none tokenId
  let (_, s2) ← decrementTotalSupply ctx s1
  let events := SDK.Events.publish s2.events ctx.contractId
    [.symbol "burn".toUTF8, fromAddr.value] (encodeU32 tokenId)
  return { s2 with events }

/-- Controller/admin-gated NFT burn without holder authorization, matching `PositionNft::burn`
(`contracts/position-nft/src/contract.rs:89-96`). -/
def privilegedBurn (ctx : LedgerState.Context) (state : LedgerState.State)
    (controller : StellarAsset.Address) (tokenId : UInt32) :
    Except HostError LedgerState.State := do
  let authed ← LedgerState.authorizeAddress ctx state controller.toStrKey
  let owner ← ownerOf ctx authed tokenId
  let s1 ← updateCore ctx authed (some owner) none tokenId
  let (_, s2) ← decrementTotalSupply ctx s1
  let events := SDK.Events.publish s2.events ctx.contractId
    [.symbol "burn".toUTF8, owner.value] (encodeU32 tokenId)
  return { s2 with events }

/-! ## Storage Projection Bridge & Step-Effect Lemmas -/

theorem ownerOf_ok_eq_ownerOfSlot {ctx : LedgerState.Context} {state : LedgerState.State}
    {tokenId : UInt32} {owner : StellarAsset.Address}
    (ok : ownerOf ctx state tokenId = .ok owner) :
    ownerOfSlot ctx.contractId state.store tokenId = some owner := by
  unfold ownerOf at ok
  obtain ⟨opt, hGet, hDone⟩ := successfulBind ok
  have hGetRaw : SDK.Storage.get ctx.storage state.store .persistent ownerCodec tokenId = .ok opt := by
    cases h : SDK.Storage.get ctx.storage state.store .persistent ownerCodec tokenId <;>
      simp [h, Except.mapError] at hGet
    exact congrArg Except.ok hGet
  cases opt with
  | none => simp [throw, throwThe, MonadExceptOf.throw] at hDone
  | some addr =>
    simp [Pure.pure, Except.pure] at hDone; subst addr
    rw [SDK.Storage.get_spec] at hGetRaw
    cases hEnf : Host.Storage.enforce ctx.storage
        (ctx.storage.slot .persistent (ownerKey tokenId)) .readOnly with
    | error _ => simp [ownerCodec, hEnf] at hGetRaw
    | ok _ =>
      simp only [ownerCodec, hEnf] at hGetRaw
      cases hVal : Host.Storage.valueAt state.store
          (ctx.storage.slot .persistent (ownerKey tokenId)) with
      | none => simp [hVal] at hGetRaw
      | some raw =>
        simp only [hVal] at hGetRaw
        cases hDec : StellarAsset.address raw with
        | error _ => simp [hDec, Except.map, Except.mapError] at hGetRaw
        | ok a =>
          simp [hDec, Except.map, Except.mapError] at hGetRaw; subst a
          simp [ownerOfSlot, LedgerState.Context.contractId, Host.Storage.Context.slot] at hVal ⊢
          simp [hVal, hDec]

theorem balance_ok_eq_nftBalOf {ctx : LedgerState.Context} {state : LedgerState.State}
    {owner : StellarAsset.Address} {v : UInt32}
    (ok : balance ctx state owner = .ok v) :
    v = nftBalOf ctx.contractId state.store owner := by
  unfold balance at ok
  obtain ⟨opt, hGet, hDone⟩ := successfulBind ok
  cases hDone
  have hGetRaw : SDK.Storage.get ctx.storage state.store .persistent balanceCodec owner = .ok opt := by
    cases h : SDK.Storage.get ctx.storage state.store .persistent balanceCodec owner <;>
      simp [h, Except.mapError] at hGet
    exact congrArg Except.ok hGet
  rw [SDK.Storage.get_spec] at hGetRaw
  cases hEnf : Host.Storage.enforce ctx.storage
      (ctx.storage.slot .persistent (balanceKey owner)) .readOnly with
  | error _ => simp [balanceCodec, hEnf] at hGetRaw
  | ok _ =>
    simp only [balanceCodec, hEnf] at hGetRaw
    cases hVal : Host.Storage.valueAt state.store
        (ctx.storage.slot .persistent (balanceKey owner)) with
    | none =>
      simp [hVal] at hGetRaw; subst opt
      simp [nftBalOf, LedgerState.Context.contractId, Host.Storage.Context.slot] at hVal ⊢
      simp [hVal]
    | some raw =>
      simp only [hVal] at hGetRaw
      cases hDec : decodeU32 raw with
      | error _ => simp [hDec, Except.map, Except.mapError] at hGetRaw
      | ok u =>
        simp [hDec, Except.map, Except.mapError] at hGetRaw; subst opt
        simp [nftBalOf, LedgerState.Context.contractId, Host.Storage.Context.slot] at hVal ⊢
        simp [hVal, hDec]

theorem totalSupply_ok_eq_nftSupplyOf {ctx : LedgerState.Context} {state : LedgerState.State}
    {v : UInt32} (ok : totalSupply ctx state = .ok v) :
    v = nftSupplyOf ctx.contractId state.store := by
  unfold totalSupply at ok
  obtain ⟨opt, hGet, hDone⟩ := successfulBind ok
  cases hDone
  have hGetRaw : SDK.Storage.get ctx.storage state.store .instance totalSupplyCodec () = .ok opt := by
    cases h : SDK.Storage.get ctx.storage state.store .instance totalSupplyCodec () <;>
      simp [h, Except.mapError] at hGet
    exact congrArg Except.ok hGet
  rw [SDK.Storage.get_spec] at hGetRaw
  cases hEnf : Host.Storage.enforce ctx.storage
      (ctx.storage.slot .instance totalSupplyKey) .readOnly with
  | error _ => simp [totalSupplyCodec, hEnf] at hGetRaw
  | ok _ =>
    simp only [totalSupplyCodec, hEnf] at hGetRaw
    cases hVal : Host.Storage.valueAt state.store (ctx.storage.slot .instance totalSupplyKey) with
    | none =>
      simp [hVal] at hGetRaw; subst opt
      simp [nftSupplyOf, LedgerState.Context.contractId, Host.Storage.Context.slot] at hVal ⊢
      simp [hVal]
    | some raw =>
      simp only [hVal] at hGetRaw
      cases hDec : decodeU32 raw with
      | error _ => simp [hDec, Except.map, Except.mapError] at hGetRaw
      | ok u =>
        simp [hDec, Except.map, Except.mapError] at hGetRaw; subst opt
        simp [nftSupplyOf, LedgerState.Context.contractId, Host.Storage.Context.slot] at hVal ⊢
        simp [hVal, hDec]

theorem nextTokenId_ok_eq_counterOf {ctx : LedgerState.Context} {state : LedgerState.State}
    {v : UInt32} (ok : nextTokenId ctx state = .ok v) :
    v = counterOf ctx.contractId state.store := by
  unfold nextTokenId at ok
  obtain ⟨opt, hGet, hDone⟩ := successfulBind ok
  cases hDone
  have hGetRaw : SDK.Storage.get ctx.storage state.store .instance tokenIdCounterCodec () = .ok opt := by
    cases h : SDK.Storage.get ctx.storage state.store .instance tokenIdCounterCodec () <;>
      simp [h, Except.mapError] at hGet
    exact congrArg Except.ok hGet
  rw [SDK.Storage.get_spec] at hGetRaw
  cases hEnf : Host.Storage.enforce ctx.storage
      (ctx.storage.slot .instance tokenIdCounterKey) .readOnly with
  | error _ => simp [tokenIdCounterCodec, hEnf] at hGetRaw
  | ok _ =>
    simp only [tokenIdCounterCodec, hEnf] at hGetRaw
    cases hVal : Host.Storage.valueAt state.store (ctx.storage.slot .instance tokenIdCounterKey) with
    | none =>
      simp [hVal] at hGetRaw; subst opt
      simp [counterOf, LedgerState.Context.contractId, Host.Storage.Context.slot] at hVal ⊢
      simp [hVal]
    | some raw =>
      simp only [hVal] at hGetRaw
      cases hDec : decodeU32 raw with
      | error _ => simp [hDec, Except.map, Except.mapError] at hGetRaw
      | ok u =>
        simp [hDec, Except.map, Except.mapError] at hGetRaw; subst opt
        simp [counterOf, LedgerState.Context.contractId, Host.Storage.Context.slot] at hVal ⊢
        simp [hVal, hDec]

theorem authorizeAddress_preserves_nft_projections {ctx : LedgerState.Context}
    {state next : LedgerState.State} {addr : StrKey.Address}
    (ok : LedgerState.authorizeAddress ctx state addr = .ok next) :
    (∀ t, ownerOfSlot ctx.contractId next.store t = ownerOfSlot ctx.contractId state.store t) ∧
    (∀ a, nftBalOf ctx.contractId next.store a = nftBalOf ctx.contractId state.store a) ∧
    (∀ t, approvalEntryOf ctx.contractId ctx.time next.store t =
      approvalEntryOf ctx.contractId ctx.time state.store t) ∧
    counterOf ctx.contractId next.store = counterOf ctx.contractId state.store ∧
    nftSupplyOf ctx.contractId next.store = nftSupplyOf ctx.contractId state.store := by
  have hPres := LedgerState.authorizeAddress_preserves_non_nonce_slots ok
  refine ⟨fun t => ownerOfSlot_congr (hPres _ fun k hEq => ?_),
    fun a => nftBalOf_congr (hPres _ fun k hEq => ?_),
    fun t => approvalEntryOf_congr (hPres _ (approvalSlot_ne_nonceSlot ctx.storage t)),
    counterOf_congr (hPres _ fun k hEq => ?_),
    nftSupplyOf_congr (hPres _ fun k hEq => ?_)⟩
  all_goals
    have hDur := congrArg Host.Storage.Slot.durability hEq
    simp [LedgerState.nonceSlot_durability] at hDur

private theorem decreaseBalance_one_effect {ctx : LedgerState.Context}
    {state next : LedgerState.State} {fromAddr : StellarAsset.Address}
    (ok : decreaseBalance ctx state fromAddr 1 = .ok next) :
    1 ≤ (nftBalOf ctx.contractId state.store fromAddr).toNat ∧
    (nftBalOf ctx.contractId next.store fromAddr).toNat =
      (nftBalOf ctx.contractId state.store fromAddr).toNat - 1 ∧
    (∀ other, other ≠ fromAddr →
      nftBalOf ctx.contractId next.store other = nftBalOf ctx.contractId state.store other) ∧
    (∀ slot, slot ≠ ctx.storage.slot .persistent (balanceKey fromAddr) →
      next.store slot = state.store slot) := by
  unfold decreaseBalance at ok
  obtain ⟨cur, hCur, ok⟩ := successfulBind ok
  have hCurEq := balance_ok_eq_nftBalOf hCur
  have hOne : (1 : UInt32).toNat = 1 := rfl
  rw [hOne] at ok
  by_cases hLt : cur.toNat < 1
  · simp [hLt, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hLt, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    obtain ⟨store, hSet, hDone⟩ := successfulBind ok
    cases hDone
    have hPut := Host.Storage.put_contract_data_effect _ _ _ _ _ _ (mapError_eq_ok hSet)
    dsimp [balanceCodec] at hPut
    have hValAt : Host.Storage.valueAt store ⟨ctx.contractId, .persistent, balanceKey fromAddr⟩ =
        some (encodeU32 (UInt32.ofNat (cur.toNat - 1))) := hPut.1
    have hBound : cur.toNat - 1 < UInt32.size :=
      Nat.lt_of_le_of_lt (Nat.sub_le _ _) cur.toNat_lt_size
    have hToNat : (UInt32.ofNat (cur.toNat - 1)).toNat = cur.toNat - 1 :=
      UInt32.toNat_ofNat_of_lt' hBound
    have hNextBal : nftBalOf ctx.contractId store fromAddr = UInt32.ofNat (cur.toNat - 1) := by
      unfold nftBalOf; rw [hValAt]; simp
    refine ⟨by rw [← hCurEq]; omega, by rw [hNextBal, hToNat, hCurEq], fun other hNe => ?_, hPut.2.2⟩
    apply nftBalOf_congr
    apply hPut.2.2
    intro hEq
    exact hNe (balanceKey_injective (congrArg Host.Storage.Slot.key hEq))

private theorem increaseBalance_one_effect {ctx : LedgerState.Context}
    {state next : LedgerState.State} {toAddr : StellarAsset.Address}
    (ok : increaseBalance ctx state toAddr 1 = .ok next) :
    (nftBalOf ctx.contractId state.store toAddr).toNat + 1 < 2 ^ 32 ∧
    (nftBalOf ctx.contractId next.store toAddr).toNat =
      (nftBalOf ctx.contractId state.store toAddr).toNat + 1 ∧
    (∀ other, other ≠ toAddr →
      nftBalOf ctx.contractId next.store other = nftBalOf ctx.contractId state.store other) ∧
    (∀ slot, slot ≠ ctx.storage.slot .persistent (balanceKey toAddr) →
      next.store slot = state.store slot) := by
  unfold increaseBalance at ok
  obtain ⟨cur, hCur, ok⟩ := successfulBind ok
  have hCurEq := balance_ok_eq_nftBalOf hCur
  have hOne : (1 : UInt32).toNat = 1 := rfl
  rw [hOne] at ok
  by_cases hOv : 2 ^ 32 ≤ cur.toNat + 1
  · simp [hOv, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hOv, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    obtain ⟨store, hSet, hDone⟩ := successfulBind ok
    cases hDone
    have hPut := Host.Storage.put_contract_data_effect _ _ _ _ _ _ (mapError_eq_ok hSet)
    dsimp [balanceCodec] at hPut
    have hValAt : Host.Storage.valueAt store ⟨ctx.contractId, .persistent, balanceKey toAddr⟩ =
        some (encodeU32 (UInt32.ofNat (cur.toNat + 1))) := hPut.1
    have hBound : cur.toNat + 1 < UInt32.size := by change cur.toNat + 1 < 4294967296; omega
    have hToNat : (UInt32.ofNat (cur.toNat + 1)).toNat = cur.toNat + 1 :=
      UInt32.toNat_ofNat_of_lt' hBound
    have hNextBal : nftBalOf ctx.contractId store toAddr = UInt32.ofNat (cur.toNat + 1) := by
      unfold nftBalOf; rw [hValAt]; simp
    refine ⟨by rw [← hCurEq]; omega, by rw [hNextBal, hToNat, hCurEq], fun other hNe => ?_, hPut.2.2⟩
    apply nftBalOf_congr
    apply hPut.2.2
    intro hEq
    exact hNe (balanceKey_injective (congrArg Host.Storage.Slot.key hEq))

private theorem debitAndClearApproval_effect {ctx : LedgerState.Context}
    {state next : LedgerState.State} {fromAddr : StellarAsset.Address} {tokenId : UInt32}
    (ok : debitAndClearApproval ctx state fromAddr tokenId = .ok next) :
    ownerOfSlot ctx.contractId state.store tokenId = some fromAddr ∧
    1 ≤ (nftBalOf ctx.contractId state.store fromAddr).toNat ∧
    (nftBalOf ctx.contractId next.store fromAddr).toNat =
      (nftBalOf ctx.contractId state.store fromAddr).toNat - 1 ∧
    (∀ other, other ≠ fromAddr →
      nftBalOf ctx.contractId next.store other = nftBalOf ctx.contractId state.store other) ∧
    next.store (ctx.storage.slot .temporary (approvalKey tokenId)) = none ∧
    approvalEntryOf ctx.contractId ctx.time next.store tokenId = none ∧
    (∀ slot, slot ≠ ctx.storage.slot .persistent (balanceKey fromAddr) →
      slot ≠ ctx.storage.slot .temporary (approvalKey tokenId) →
      next.store slot = state.store slot) := by
  unfold debitAndClearApproval at ok
  obtain ⟨owner, hOwn, ok⟩ := successfulBind ok
  have hOwnSlot := ownerOf_ok_eq_ownerOfSlot hOwn
  by_cases hWrong : (owner != fromAddr) = true
  · simp [hWrong, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · have hEqOwn : owner = fromAddr := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hWrong; exact hWrong
    subst hEqOwn
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Pure.pure, Except.pure, Bind.bind, Except.bind] at ok
    obtain ⟨s1, hDec, ok⟩ := successfulBind ok
    obtain ⟨store, hRem, hDone⟩ := successfulBind ok
    cases hDone
    obtain ⟨hGe1, hBalFrom1, hBalOther1, hSlots1⟩ := decreaseBalance_one_effect hDec
    have hDel := Host.Storage.del_contract_data_effect _ _ _ _ _ (mapError_eq_ok hRem)
    dsimp [approvalCodec] at hDel
    have hPersNeTemp : ∀ a,
        ctx.storage.slot .persistent (balanceKey a) ≠
          ctx.storage.slot .temporary (approvalKey tokenId) := by
      intro a hEq; cases congrArg Host.Storage.Slot.durability hEq
    have hAppNone : approvalEntryOf ctx.contractId ctx.time store tokenId = none := by
      unfold approvalEntryOf Host.Storage.valueAt
      have hNone' : store ⟨ctx.contractId, .temporary, approvalKey tokenId⟩ = none := hDel.1
      rw [hNone']; rfl
    refine ⟨hOwnSlot, hGe1, ?_, ?_, hDel.1, hAppNone,
      fun slot h1 h2 => (hDel.2 slot h2).trans (hSlots1 slot h1)⟩
    · dsimp only
      rw [← hBalFrom1]
      exact congrArg UInt32.toNat (nftBalOf_congr (hDel.2 _ (hPersNeTemp owner)))
    · intro other hNe
      dsimp only
      exact (nftBalOf_congr (hDel.2 _ (hPersNeTemp other))).trans (hBalOther1 other hNe)

private theorem creditAndSetOwner_effect {ctx : LedgerState.Context}
    {state next : LedgerState.State} {toAddr : StellarAsset.Address} {tokenId : UInt32}
    (ok : creditAndSetOwner ctx state toAddr tokenId = .ok next) :
    (nftBalOf ctx.contractId next.store toAddr).toNat =
      (nftBalOf ctx.contractId state.store toAddr).toNat + 1 ∧
    (∀ other, other ≠ toAddr →
      nftBalOf ctx.contractId next.store other = nftBalOf ctx.contractId state.store other) ∧
    ownerOfSlot ctx.contractId next.store tokenId = some toAddr ∧
    (∀ otherId, otherId ≠ tokenId →
      ownerOfSlot ctx.contractId next.store otherId = ownerOfSlot ctx.contractId state.store otherId) ∧
    (∀ slot, slot ≠ ctx.storage.slot .persistent (balanceKey toAddr) →
      slot ≠ ctx.storage.slot .persistent (ownerKey tokenId) →
      next.store slot = state.store slot) := by
  unfold creditAndSetOwner at ok
  obtain ⟨s1, hInc, ok⟩ := successfulBind ok
  obtain ⟨store, hSet, hDone⟩ := successfulBind ok
  cases hDone
  obtain ⟨_, hBalTo1, hBalOther1, hSlots1⟩ := increaseBalance_one_effect hInc
  have hPut := Host.Storage.put_contract_data_effect _ _ _ _ _ _ (mapError_eq_ok hSet)
  dsimp [ownerCodec] at hPut
  have hBalNeOwn : ∀ a,
      ctx.storage.slot .persistent (balanceKey a) ≠
        ctx.storage.slot .persistent (ownerKey tokenId) := by
    intro a hEq
    exact ownerKey_ne_balanceKey tokenId a (congrArg Host.Storage.Slot.key hEq).symm
  have hOwnSet : ownerOfSlot ctx.contractId store tokenId = some toAddr := by
    unfold ownerOfSlot
    have hValAt : Host.Storage.valueAt store ⟨ctx.contractId, .persistent, ownerKey tokenId⟩ =
        some toAddr.value := hPut.1
    rw [hValAt]; simp
  refine ⟨?_, ?_, hOwnSet, ?_, fun slot h1 h2 => (hPut.2.2 slot h2).trans (hSlots1 slot h1)⟩
  · dsimp only
    rw [← hBalTo1]
    exact congrArg UInt32.toNat (nftBalOf_congr (hPut.2.2 _ (hBalNeOwn toAddr)))
  · intro other hNe
    dsimp only
    exact (nftBalOf_congr (hPut.2.2 _ (hBalNeOwn other))).trans (hBalOther1 other hNe)
  · intro otherId hNe
    have hOwnNe : ctx.storage.slot .persistent (ownerKey otherId) ≠
        ctx.storage.slot .persistent (ownerKey tokenId) := by
      intro hEq; exact hNe (ownerKey_injective (congrArg Host.Storage.Slot.key hEq))
    have hOwnNeBal : ctx.storage.slot .persistent (ownerKey otherId) ≠
        ctx.storage.slot .persistent (balanceKey toAddr) := by
      intro hEq; exact ownerKey_ne_balanceKey otherId toAddr (congrArg Host.Storage.Slot.key hEq)
    exact (ownerOfSlot_congr (hPut.2.2 _ hOwnNe)).trans (ownerOfSlot_congr (hSlots1 _ hOwnNeBal))

private theorem updateCore_transfer_effect {ctx : LedgerState.Context}
    {state next : LedgerState.State} {fromAddr toAddr : StellarAsset.Address} {tokenId : UInt32}
    (ok : updateCore ctx state (some fromAddr) (some toAddr) tokenId = .ok next) :
    ownerOfSlot ctx.contractId state.store tokenId = some fromAddr ∧
    ownerOfSlot ctx.contractId next.store tokenId = some toAddr ∧
    (∀ otherId, otherId ≠ tokenId →
      ownerOfSlot ctx.contractId next.store otherId = ownerOfSlot ctx.contractId state.store otherId) ∧
    next.store (ctx.storage.slot .temporary (approvalKey tokenId)) = none ∧
    approvalEntryOf ctx.contractId ctx.time next.store tokenId = none ∧
    (fromAddr ≠ toAddr →
      (nftBalOf ctx.contractId next.store fromAddr).toNat =
        (nftBalOf ctx.contractId state.store fromAddr).toNat - 1 ∧
      (nftBalOf ctx.contractId next.store toAddr).toNat =
        (nftBalOf ctx.contractId state.store toAddr).toNat + 1 ∧
      (nftBalOf ctx.contractId next.store fromAddr).toNat +
          (nftBalOf ctx.contractId next.store toAddr).toNat =
        (nftBalOf ctx.contractId state.store fromAddr).toNat +
          (nftBalOf ctx.contractId state.store toAddr).toNat) ∧
    (fromAddr = toAddr →
      nftBalOf ctx.contractId next.store fromAddr = nftBalOf ctx.contractId state.store fromAddr) ∧
    (∀ other, other ≠ fromAddr → other ≠ toAddr →
      nftBalOf ctx.contractId next.store other = nftBalOf ctx.contractId state.store other) ∧
    (∀ slot, slot.durability = .instance → next.store slot = state.store slot) := by
  unfold updateCore at ok
  obtain ⟨mid, hDeb, hCred⟩ := successfulBind ok
  obtain ⟨hOwnBefore, hGe1, hMidFrom, hMidOther, hMidAppSlot, _, hMidSlots⟩ :=
    debitAndClearApproval_effect hDeb
  obtain ⟨hNextTo, hNextOther, hOwnAfter, hOwnOther, hNextSlots⟩ :=
    creditAndSetOwner_effect hCred
  have hTempSlot : next.store (ctx.storage.slot .temporary (approvalKey tokenId)) = none := by
    have h1 : ctx.storage.slot .temporary (approvalKey tokenId) ≠
        ctx.storage.slot .persistent (balanceKey toAddr) := by
      intro h; cases congrArg Host.Storage.Slot.durability h
    have h2 : ctx.storage.slot .temporary (approvalKey tokenId) ≠
        ctx.storage.slot .persistent (ownerKey tokenId) := by
      intro h; cases congrArg Host.Storage.Slot.durability h
    exact (hNextSlots _ h1 h2).trans hMidAppSlot
  have hAppNone : approvalEntryOf ctx.contractId ctx.time next.store tokenId = none := by
    unfold approvalEntryOf Host.Storage.valueAt
    have hTemp' : next.store ⟨ctx.contractId, .temporary, approvalKey tokenId⟩ = none := hTempSlot
    rw [hTemp']; rfl
  have hOtherIds : ∀ otherId, otherId ≠ tokenId →
      ownerOfSlot ctx.contractId next.store otherId =
        ownerOfSlot ctx.contractId state.store otherId := by
    intro otherId hNe
    refine (hOwnOther otherId hNe).trans (ownerOfSlot_congr (hMidSlots _ ?_ ?_))
    · intro hEq; exact ownerKey_ne_balanceKey otherId fromAddr (congrArg Host.Storage.Slot.key hEq)
    · intro hEq; cases congrArg Host.Storage.Slot.durability hEq
  refine ⟨hOwnBefore, hOwnAfter, hOtherIds, hTempSlot, hAppNone, ?_, ?_, ?_, ?_⟩
  · intro hNe
    have hF : (nftBalOf ctx.contractId next.store fromAddr).toNat =
        (nftBalOf ctx.contractId state.store fromAddr).toNat - 1 := by
      rw [hNextOther fromAddr hNe, hMidFrom]
    have hT : (nftBalOf ctx.contractId next.store toAddr).toNat =
        (nftBalOf ctx.contractId state.store toAddr).toNat + 1 := by
      rw [hNextTo, hMidOther toAddr (Ne.symm hNe)]
    exact ⟨hF, hT, by omega⟩
  · intro hSame
    subst hSame
    apply UInt32.eq_of_toBitVec_eq
    apply BitVec.eq_of_toNat_eq
    change (nftBalOf ctx.contractId next.store fromAddr).toNat =
      (nftBalOf ctx.contractId state.store fromAddr).toNat
    rw [hNextTo, hMidFrom]
    omega
  · intro other h1 h2
    exact (hNextOther other h2).trans (hMidOther other h1)
  · intro slot hInst
    refine (hNextSlots slot ?_ ?_).trans (hMidSlots slot ?_ ?_)
    all_goals
      intro hEq
      have hDur := congrArg Host.Storage.Slot.durability hEq
      rw [hInst] at hDur
      simp [Host.Storage.Context.slot] at hDur

/-! ## Flagship Security & Conservation Theorems -/

/-- 1. `mintWithId_duplicate_rejected`: minting a `tokenId` that already has an `.persistent`
`Owner(tokenId)` entry is rejected with `tokenAlreadyMinted` and cannot overwrite its owner. -/
theorem mintWithId_duplicate_rejected (ctx : LedgerState.Context) (state : LedgerState.State)
    (toAddr : StellarAsset.Address) (tokenId : UInt32)
    (alreadyExists : SDK.Storage.has ctx.storage state.store .persistent ownerCodec tokenId =
      .ok true) :
    mintWithId ctx state toAddr tokenId = .error tokenAlreadyMinted ∧
    LedgerState.runAtomic
      (fun s tid => (mintWithId ctx s toAddr tid).map ((), ·)) state tokenId =
        (.error tokenAlreadyMinted, state) := by
  have hErr : mintWithId ctx state toAddr tokenId = .error tokenAlreadyMinted := by
    simp [mintWithId, alreadyExists, Except.mapError, Bind.bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw]
  exact ⟨hErr, LedgerState.runAtomic_error (by simp [hErr, Except.map])⟩

/-- 2a. `transfer_wrong_owner_rejected`: transferring `tokenId` when `ownerOf tokenId ≠ fromAddr`
is rejected with `incorrectOwner` and rolls back atomically. -/
theorem transfer_wrong_owner_rejected (ctx : LedgerState.Context)
    (state authed : LedgerState.State) (fromAddr toAddr actualOwner : StellarAsset.Address)
    (tokenId : UInt32)
    (hAuth : LedgerState.authorizeAddress ctx state fromAddr.toStrKey = .ok authed)
    (hOwn : ownerOf ctx authed tokenId = .ok actualOwner)
    (wrongOwner : actualOwner ≠ fromAddr) :
    transfer ctx state fromAddr toAddr tokenId = .error incorrectOwner ∧
    LedgerState.runAtomic
      (fun s tid => (transfer ctx s fromAddr toAddr tid).map ((), ·)) state tokenId =
        (.error incorrectOwner, state) := by
  have hBne : (actualOwner != fromAddr) = true := bne_iff_ne.mpr wrongOwner
  have hErr : transfer ctx state fromAddr toAddr tokenId = .error incorrectOwner := by
    simp [transfer, hAuth, updateCore, debitAndClearApproval, hOwn, hBne,
      Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  exact ⟨hErr, LedgerState.runAtomic_error (by simp [hErr, Except.map])⟩

/-- 2b. `transfer_unauthorized_rollback`: unauthorized `from` fails and rolls back atomically. -/
theorem transfer_unauthorized_rollback (ctx : LedgerState.Context) (state : LedgerState.State)
    (fromId : SourceAccountAuth.Account) (toAddr : StellarAsset.Address) (tokenId : UInt32)
    (noSigned : state.signedAuthorization = none)
    (nonempty : state.auth.frames ≠ [])
    (wrong : fromId ≠ state.auth.source) :
    LedgerState.runAtomic
      (fun s tid => (transfer ctx s (.account fromId) toAddr tid).map ((), ·)) state tokenId =
        (.error (.hostError 9 6), state) := by
  apply LedgerState.runAtomic_error
  have hAuth := LedgerState.authorizeAddress_source_wrong_account ctx state fromId .current
    noSigned nonempty wrong
  simp [transfer, StellarAsset.Address.toStrKey, hAuth, Bind.bind, Except.bind, Except.map]

/-- 3. `transfer_clears_approval`: after any successful `transfer` or `transferFrom`, the
`.temporary` `Approval(tokenId)` slot is cleared (`none`), preventing stale-approval theft. -/
theorem transfer_clears_approval {ctx : LedgerState.Context}
    {state next : LedgerState.State} {fromAddr toAddr : StellarAsset.Address} {tokenId : UInt32} :
    (transfer ctx state fromAddr toAddr tokenId = .ok next →
      next.store (ctx.storage.slot .temporary (approvalKey tokenId)) = none ∧
      approvalEntryOf ctx.contractId ctx.time next.store tokenId = none) ∧
    (∀ spender, transferFrom ctx state spender fromAddr toAddr tokenId = .ok next →
      next.store (ctx.storage.slot .temporary (approvalKey tokenId)) = none ∧
      approvalEntryOf ctx.contractId ctx.time next.store tokenId = none) := by
  refine ⟨fun ok => ?_, fun spender ok => ?_⟩
  · unfold transfer at ok
    obtain ⟨authed, _, ok⟩ := successfulBind ok
    obtain ⟨updated, hUpd, hDone⟩ := successfulBind ok
    cases hDone
    obtain ⟨_, _, _, hSlot, hEntry, _, _, _, _⟩ := updateCore_transfer_effect hUpd
    exact ⟨hSlot, hEntry⟩
  · unfold transferFrom at ok
    obtain ⟨authed, _, ok⟩ := successfulBind ok
    obtain ⟨⟨⟩, _, ok⟩ := successfulBind ok
    obtain ⟨updated, hUpd, hDone⟩ := successfulBind ok
    cases hDone
    obtain ⟨_, _, _, hSlot, hEntry, _, _, _, _⟩ := updateCore_transfer_effect hUpd
    exact ⟨hSlot, hEntry⟩

/-- 4. `transfer_conserves_balances_and_updates_owner`: handles both `fromAddr ≠ toAddr` and
self-transfer `fromAddr = toAddr`, updates `Owner(tokenId)` to `toAddr`, preserves all other token
owners, third-party balances, and `TotalSupply`. -/
theorem transfer_conserves_balances_and_updates_owner {ctx : LedgerState.Context}
    {state next : LedgerState.State} {fromAddr toAddr : StellarAsset.Address} {tokenId : UInt32}
    (ok : transfer ctx state fromAddr toAddr tokenId = .ok next) :
    ownerOfSlot ctx.contractId state.store tokenId = some fromAddr ∧
    ownerOfSlot ctx.contractId next.store tokenId = some toAddr ∧
    (∀ otherId, otherId ≠ tokenId →
      ownerOfSlot ctx.contractId next.store otherId = ownerOfSlot ctx.contractId state.store otherId) ∧
    (fromAddr ≠ toAddr →
      (nftBalOf ctx.contractId next.store fromAddr).toNat =
        (nftBalOf ctx.contractId state.store fromAddr).toNat - 1 ∧
      (nftBalOf ctx.contractId next.store toAddr).toNat =
        (nftBalOf ctx.contractId state.store toAddr).toNat + 1 ∧
      (nftBalOf ctx.contractId next.store fromAddr).toNat +
          (nftBalOf ctx.contractId next.store toAddr).toNat =
        (nftBalOf ctx.contractId state.store fromAddr).toNat +
          (nftBalOf ctx.contractId state.store toAddr).toNat) ∧
    (fromAddr = toAddr →
      nftBalOf ctx.contractId next.store fromAddr = nftBalOf ctx.contractId state.store fromAddr) ∧
    (∀ other, other ≠ fromAddr → other ≠ toAddr →
      nftBalOf ctx.contractId next.store other = nftBalOf ctx.contractId state.store other) ∧
    nftSupplyOf ctx.contractId next.store = nftSupplyOf ctx.contractId state.store := by
  unfold transfer at ok
  obtain ⟨authed, hAuth, ok⟩ := successfulBind ok
  obtain ⟨updated, hUpd, hDone⟩ := successfulBind ok
  cases hDone
  dsimp only
  obtain ⟨hAuthOwn, hAuthBal, _, _, hAuthSup⟩ := authorizeAddress_preserves_nft_projections hAuth
  obtain ⟨hOwnBefore, hOwnAfter, hOtherOwn, _, _, hDiff, hSame, hOtherBal, hInst⟩ :=
    updateCore_transfer_effect hUpd
  have hSup : nftSupplyOf ctx.contractId updated.store = nftSupplyOf ctx.contractId state.store :=
    (nftSupplyOf_congr (hInst _ rfl)).trans hAuthSup
  refine ⟨(hAuthOwn tokenId).symm.trans hOwnBefore, hOwnAfter,
    fun oid hNe => (hOtherOwn oid hNe).trans (hAuthOwn oid), ?_, ?_, ?_, hSup⟩
  · intro hNe
    obtain ⟨hF, hT, hSum⟩ := hDiff hNe
    rw [hAuthBal fromAddr] at hF hSum
    rw [hAuthBal toAddr] at hT hSum
    exact ⟨hF, hT, hSum⟩
  · intro hEq
    exact (hSame hEq).trans (hAuthBal fromAddr)
  · intro other h1 h2
    exact (hOtherBal other h1 h2).trans (hAuthBal other)

private theorem burn_core_effect {ctx : LedgerState.Context}
    {authed s1 s2 : LedgerState.State} {owner : StellarAsset.Address} {tokenId : UInt32}
    (hUpd : updateCore ctx authed (some owner) none tokenId = .ok s1)
    (hDecSup : decrementTotalSupply ctx s1 = .ok (nftSupplyOf ctx.contractId s2.store, s2) ∨
      ∃ newSup, decrementTotalSupply ctx s1 = .ok (newSup, s2)) :
    ownerOfSlot ctx.contractId authed.store tokenId = some owner ∧
    s2.store (ctx.storage.slot .persistent (ownerKey tokenId)) = none ∧
    ownerOfSlot ctx.contractId s2.store tokenId = none ∧
    s2.store (ctx.storage.slot .temporary (approvalKey tokenId)) = none ∧
    approvalEntryOf ctx.contractId ctx.time s2.store tokenId = none ∧
    1 ≤ (nftBalOf ctx.contractId authed.store owner).toNat ∧
    (nftBalOf ctx.contractId s2.store owner).toNat =
      (nftBalOf ctx.contractId authed.store owner).toNat - 1 ∧
    1 ≤ (nftSupplyOf ctx.contractId authed.store).toNat ∧
    (nftSupplyOf ctx.contractId s2.store).toNat =
      (nftSupplyOf ctx.contractId authed.store).toNat - 1 := by
  unfold updateCore at hUpd
  obtain ⟨mid, hDeb, hRemOwn⟩ := successfulBind hUpd
  obtain ⟨hOwnBefore, hBalGe1, hMidBal, _, hMidAppSlot, _, hMidSlots⟩ :=
    debitAndClearApproval_effect hDeb
  unfold removeOwner at hRemOwn
  obtain ⟨s1Store, hDelOwn, hS1Done⟩ := successfulBind hRemOwn
  cases hS1Done
  have hDelOwnEff := Host.Storage.del_contract_data_effect _ _ _ _ _ (mapError_eq_ok hDelOwn)
  dsimp [ownerCodec] at hDelOwnEff
  have hNewSup : ∃ newSup, decrementTotalSupply ctx { mid with store := s1Store } = .ok (newSup, s2) := by
    rcases hDecSup with h1 | h2
    · exact ⟨_, h1⟩
    · exact h2
  obtain ⟨newSup, hDecOk⟩ := hNewSup
  unfold decrementTotalSupply at hDecOk
  obtain ⟨sup, hSupRead, hDecOk⟩ := successfulBind hDecOk
  have hSupEq := totalSupply_ok_eq_nftSupplyOf hSupRead
  by_cases hSupLt : sup.toNat < 1
  · simp [hSupLt, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hDecOk
  · simp only [hSupLt, ↓reduceIte, Pure.pure, Except.pure] at hDecOk
    obtain ⟨s2Store, hSetSup, hS2Done⟩ := successfulBind hDecOk
    cases hS2Done
    have hPutSup := Host.Storage.put_contract_data_effect _ _ _ _ _ _ (mapError_eq_ok hSetSup)
    dsimp [totalSupplyCodec] at hPutSup
    have hNonInst : ∀ dur k, dur ≠ .instance →
        s2Store (ctx.storage.slot dur k) = s1Store (ctx.storage.slot dur k) := by
      intro dur k hNe
      apply hPutSup.2.2
      intro hEq; exact hNe (congrArg Host.Storage.Slot.durability hEq)
    have hOwnSlotNone : s2Store (ctx.storage.slot .persistent (ownerKey tokenId)) = none :=
      (hNonInst .persistent _ (by decide)).trans hDelOwnEff.1
    have hOwnProjNone : ownerOfSlot ctx.contractId s2Store tokenId = none := by
      unfold ownerOfSlot Host.Storage.valueAt
      have h' : s2Store ⟨ctx.contractId, .persistent, ownerKey tokenId⟩ = none := hOwnSlotNone
      rw [h']; rfl
    have hAppSlotNone : s2Store (ctx.storage.slot .temporary (approvalKey tokenId)) = none := by
      rw [hNonInst .temporary _ (by decide)]
      refine (hDelOwnEff.2 _ ?_).trans hMidAppSlot
      intro hEq; cases congrArg Host.Storage.Slot.durability hEq
    have hAppProjNone : approvalEntryOf ctx.contractId ctx.time s2Store tokenId = none := by
      unfold approvalEntryOf Host.Storage.valueAt
      have h' : s2Store ⟨ctx.contractId, .temporary, approvalKey tokenId⟩ = none := hAppSlotNone
      rw [h']; rfl
    have hBalS2 : (nftBalOf ctx.contractId s2Store owner).toNat =
        (nftBalOf ctx.contractId authed.store owner).toNat - 1 := by
      have h1 : nftBalOf ctx.contractId s2Store owner = nftBalOf ctx.contractId s1Store owner :=
        nftBalOf_congr (hNonInst .persistent _ (by decide))
      have h2 : nftBalOf ctx.contractId s1Store owner = nftBalOf ctx.contractId mid.store owner := by
        apply nftBalOf_congr
        apply hDelOwnEff.2
        intro hEq
        exact ownerKey_ne_balanceKey tokenId owner (congrArg Host.Storage.Slot.key hEq).symm
      rw [h1, h2, hMidBal]
    have hSupS1Eq : nftSupplyOf ctx.contractId s1Store = nftSupplyOf ctx.contractId authed.store := by
      have h1 : nftSupplyOf ctx.contractId s1Store = nftSupplyOf ctx.contractId mid.store :=
        nftSupplyOf_congr (hDelOwnEff.2 _ (by intro h; cases congrArg Host.Storage.Slot.durability h))
      have h2 : nftSupplyOf ctx.contractId mid.store = nftSupplyOf ctx.contractId authed.store :=
        nftSupplyOf_congr (hMidSlots _ (by intro h; cases congrArg Host.Storage.Slot.durability h)
          (by intro h; cases congrArg Host.Storage.Slot.durability h))
      exact h1.trans h2
    have hSupS2 : nftSupplyOf ctx.contractId s2Store = UInt32.ofNat (sup.toNat - 1) := by
      unfold nftSupplyOf
      have hValAt : Host.Storage.valueAt s2Store ⟨ctx.contractId, .instance, totalSupplyKey⟩ =
          some (encodeU32 (UInt32.ofNat (sup.toNat - 1))) := hPutSup.1
      rw [hValAt]; simp
    have hSupToNat : (UInt32.ofNat (sup.toNat - 1)).toNat = sup.toNat - 1 :=
      UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le _ _) sup.toNat_lt_size)
    refine ⟨hOwnBefore, hOwnSlotNone, hOwnProjNone, hAppSlotNone, hAppProjNone,
      hBalGe1, hBalS2, ?_, ?_⟩
    · dsimp only at hSupEq; rw [← hSupS1Eq, ← hSupEq]; omega
    · dsimp only at *; rw [hSupS2, hSupToNat, hSupEq, hSupS1Eq]

/-- 5. `burn_removes_owner_clears_approval_and_decrements_supply`: both holder-authorized `burn`
and controller-gated `privilegedBurn` (`PositionNft::burn`) delete `Owner(tokenId)`, clear
`.temporary` `Approval(tokenId)`, and decrement `Balance(owner)` and `TotalSupply` by `1`. -/
theorem burn_removes_owner_clears_approval_and_decrements_supply {ctx : LedgerState.Context}
    {state next : LedgerState.State} {fromAddr controller : StellarAsset.Address}
    {tokenId : UInt32} :
    (burn ctx state fromAddr tokenId = .ok next →
      ownerOfSlot ctx.contractId state.store tokenId = some fromAddr ∧
      next.store (ctx.storage.slot .persistent (ownerKey tokenId)) = none ∧
      ownerOfSlot ctx.contractId next.store tokenId = none ∧
      next.store (ctx.storage.slot .temporary (approvalKey tokenId)) = none ∧
      approvalEntryOf ctx.contractId ctx.time next.store tokenId = none ∧
      1 ≤ (nftBalOf ctx.contractId state.store fromAddr).toNat ∧
      (nftBalOf ctx.contractId next.store fromAddr).toNat =
        (nftBalOf ctx.contractId state.store fromAddr).toNat - 1 ∧
      1 ≤ (nftSupplyOf ctx.contractId state.store).toNat ∧
      (nftSupplyOf ctx.contractId next.store).toNat =
        (nftSupplyOf ctx.contractId state.store).toNat - 1) ∧
    (privilegedBurn ctx state controller tokenId = .ok next →
      ∃ owner,
        ownerOfSlot ctx.contractId state.store tokenId = some owner ∧
        next.store (ctx.storage.slot .persistent (ownerKey tokenId)) = none ∧
        ownerOfSlot ctx.contractId next.store tokenId = none ∧
        next.store (ctx.storage.slot .temporary (approvalKey tokenId)) = none ∧
        approvalEntryOf ctx.contractId ctx.time next.store tokenId = none ∧
        1 ≤ (nftBalOf ctx.contractId state.store owner).toNat ∧
        (nftBalOf ctx.contractId next.store owner).toNat =
          (nftBalOf ctx.contractId state.store owner).toNat - 1 ∧
        1 ≤ (nftSupplyOf ctx.contractId state.store).toNat ∧
        (nftSupplyOf ctx.contractId next.store).toNat =
          (nftSupplyOf ctx.contractId state.store).toNat - 1) := by
  refine ⟨fun ok => ?_, fun ok => ?_⟩
  · unfold burn at ok
    obtain ⟨authed, hAuth, ok⟩ := successfulBind ok
    obtain ⟨s1, hUpd, ok⟩ := successfulBind ok
    obtain ⟨⟨newSup, s2⟩, hDec, hDone⟩ := successfulBind ok
    cases hDone
    dsimp only
    obtain ⟨hAuthOwn, hAuthBal, _, _, hAuthSup⟩ := authorizeAddress_preserves_nft_projections hAuth
    have hCore := burn_core_effect hUpd (.inr ⟨newSup, hDec⟩)
    rw [hAuthOwn tokenId] at hCore
    rw [hAuthBal fromAddr] at hCore
    rw [hAuthSup] at hCore
    exact hCore
  · unfold privilegedBurn at ok
    obtain ⟨authed, hAuth, ok⟩ := successfulBind ok
    obtain ⟨owner, _, ok⟩ := successfulBind ok
    obtain ⟨s1, hUpd, ok⟩ := successfulBind ok
    obtain ⟨⟨newSup, s2⟩, hDec, hDone⟩ := successfulBind ok
    cases hDone
    dsimp only
    obtain ⟨hAuthOwn, hAuthBal, _, _, hAuthSup⟩ := authorizeAddress_preserves_nft_projections hAuth
    have hCore := burn_core_effect hUpd (.inr ⟨newSup, hDec⟩)
    rw [hAuthOwn tokenId] at hCore
    rw [hAuthBal owner] at hCore
    rw [hAuthSup] at hCore
    exact ⟨owner, hCore⟩

/-- 6. `sequentialMint_strictly_advances_counter`: `sequentialMint` issues the prior
`TokenIdCounter` value `issuedId`, verifies it was previously unowned, sets `Owner(issuedId)` to
`toAddr`, increments `TotalSupply`, and strictly advances `TokenIdCounter` to `issuedId + 1`. -/
theorem sequentialMint_strictly_advances_counter {ctx : LedgerState.Context}
    {state next : LedgerState.State} {toAddr : StellarAsset.Address} {issuedId : UInt32}
    (ok : sequentialMint ctx state toAddr = .ok (issuedId, next)) :
    issuedId = counterOf ctx.contractId state.store ∧
    issuedId.toNat + 1 < 2 ^ 32 ∧
    (counterOf ctx.contractId next.store).toNat = issuedId.toNat + 1 ∧
    ownerOfSlot ctx.contractId state.store issuedId = none ∧
    ownerOfSlot ctx.contractId next.store issuedId = some toAddr ∧
    (nftBalOf ctx.contractId next.store toAddr).toNat =
      (nftBalOf ctx.contractId state.store toAddr).toNat + 1 ∧
    (nftSupplyOf ctx.contractId next.store).toNat =
      (nftSupplyOf ctx.contractId state.store).toNat + 1 := by
  unfold sequentialMint at ok
  obtain ⟨⟨tid, s1⟩, hIncId, ok⟩ := successfulBind ok
  obtain ⟨s2, hMint, hDone⟩ := successfulBind ok
  cases hDone
  unfold incrementTokenId at hIncId
  obtain ⟨curId, hCurRead, hIncId⟩ := successfulBind hIncId
  have hCurEq := nextTokenId_ok_eq_counterOf hCurRead
  have hOne : (1 : UInt32).toNat = 1 := rfl
  rw [hOne] at hIncId
  by_cases hOv : 2 ^ 32 ≤ curId.toNat + 1
  · simp [hOv, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hIncId
  · simp only [hOv, ↓reduceIte, Pure.pure, Except.pure] at hIncId
    obtain ⟨s1Store, hSetCnt, hIncDone⟩ := successfulBind hIncId
    cases hIncDone
    have hPutCnt := Host.Storage.put_contract_data_effect _ _ _ _ _ _ (mapError_eq_ok hSetCnt)
    dsimp [tokenIdCounterCodec] at hPutCnt
    have hCntS1 : (counterOf ctx.contractId s1Store).toNat = issuedId.toNat + 1 := by
      unfold counterOf
      have hValAt : Host.Storage.valueAt s1Store ⟨ctx.contractId, .instance, tokenIdCounterKey⟩ =
          some (encodeU32 (UInt32.ofNat (issuedId.toNat + 1))) := hPutCnt.1
      rw [hValAt]; simp
      omega
    unfold mintWithId at hMint
    obtain ⟨existsFlag, hHas, hMint⟩ := successfulBind hMint
    cases existsFlag with
    | true => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hMint
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hMint
      obtain ⟨m1, hUpd, hMint⟩ := successfulBind hMint
      obtain ⟨⟨oldSup, m2⟩, hIncSup, hMintDone⟩ := successfulBind hMint
      cases hMintDone
      dsimp only
      have hHasRaw := mapError_eq_ok hHas
      rw [SDK.Storage.has_spec, Host.Storage.has_contract_data_spec] at hHasRaw
      obtain ⟨_, _, hIsSomeFalse⟩ := map_eq_ok hHasRaw
      have hValNoneS1 : Host.Storage.valueAt s1Store
          (ctx.storage.slot .persistent (ownerKey issuedId)) = none := by
        cases hV : Host.Storage.valueAt s1Store
            (ctx.storage.slot .persistent (ownerKey issuedId)) with
        | none => rfl
        | some entry =>
          dsimp [ownerCodec] at hIsSomeFalse
          rw [hV] at hIsSomeFalse
          cases hIsSomeFalse
      have hOwnNoneBefore : ownerOfSlot ctx.contractId state.store issuedId = none := by
        have h1 : s1Store (ctx.storage.slot .persistent (ownerKey issuedId)) =
            state.store (ctx.storage.slot .persistent (ownerKey issuedId)) :=
          hPutCnt.2.2 _ (by intro h; cases congrArg Host.Storage.Slot.durability h)
        have hSlot :
            (⟨ctx.contractId, .persistent, ownerKey issuedId⟩ :
              Host.Storage.Slot Auth.ContractId RuntimeVal) =
              ctx.storage.slot .persistent (ownerKey issuedId) := rfl
        unfold ownerOfSlot
        have hValNoneState : Host.Storage.valueAt state.store
            ⟨ctx.contractId, .persistent, ownerKey issuedId⟩ = none := by
          unfold Host.Storage.valueAt at hValNoneS1 ⊢
          rw [hSlot, ← h1]; exact hValNoneS1
        rw [hValNoneState]
      unfold updateCore at hUpd
      simp only [Pure.pure, Except.pure, Bind.bind, Except.bind] at hUpd
      obtain ⟨hBalM1, _, hOwnM1, _, hM1Slots⟩ := creditAndSetOwner_effect hUpd
      unfold incrementTotalSupply at hIncSup
      obtain ⟨sup, hSupRead, hIncSup⟩ := successfulBind hIncSup
      have hSupEq := totalSupply_ok_eq_nftSupplyOf hSupRead
      by_cases hSupOv : 2 ^ 32 ≤ sup.toNat + 1
      · simp [hSupOv, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hIncSup
      · simp only [hSupOv, ↓reduceIte, Pure.pure, Except.pure] at hIncSup
        obtain ⟨m2Store, hSetSup, hSupDone⟩ := successfulBind hIncSup
        cases hSupDone
        have hPutSup := Host.Storage.put_contract_data_effect _ _ _ _ _ _ (mapError_eq_ok hSetSup)
        dsimp [totalSupplyCodec] at hPutSup
        have hCntM2 : counterOf ctx.contractId m2Store = counterOf ctx.contractId s1Store := by
          have h1 : counterOf ctx.contractId m2Store = counterOf ctx.contractId m1.store :=
            counterOf_congr (hPutSup.2.2 _ (by
              intro h; exact tokenIdCounterKey_ne_totalSupplyKey (congrArg Host.Storage.Slot.key h)))
          have h2 : counterOf ctx.contractId m1.store = counterOf ctx.contractId s1Store :=
            counterOf_congr (hM1Slots _
              (by intro h; cases congrArg Host.Storage.Slot.durability h)
              (by intro h; cases congrArg Host.Storage.Slot.durability h))
          exact h1.trans h2
        have hOwnM2 : ownerOfSlot ctx.contractId m2Store issuedId = some toAddr :=
          (ownerOfSlot_congr (hPutSup.2.2 _
            (by intro h; cases congrArg Host.Storage.Slot.durability h))).trans hOwnM1
        have hBalM2 : (nftBalOf ctx.contractId m2Store toAddr).toNat =
            (nftBalOf ctx.contractId state.store toAddr).toNat + 1 := by
          have h1 : nftBalOf ctx.contractId m2Store toAddr = nftBalOf ctx.contractId m1.store toAddr :=
            nftBalOf_congr (hPutSup.2.2 _ (by intro h; cases congrArg Host.Storage.Slot.durability h))
          have h2 : nftBalOf ctx.contractId s1Store toAddr = nftBalOf ctx.contractId state.store toAddr :=
            nftBalOf_congr (hPutCnt.2.2 _ (by intro h; cases congrArg Host.Storage.Slot.durability h))
          dsimp only at hBalM1
          rw [h1, hBalM1, h2]
        have hSupM2 : (nftSupplyOf ctx.contractId m2Store).toNat =
            (nftSupplyOf ctx.contractId state.store).toNat + 1 := by
          have hValSup : Host.Storage.valueAt m2Store ⟨ctx.contractId, .instance, totalSupplyKey⟩ =
              some (encodeU32 (UInt32.ofNat (oldSup.toNat + 1))) := hPutSup.1
          have hNextSup : (nftSupplyOf ctx.contractId m2Store).toNat = oldSup.toNat + 1 := by
            unfold nftSupplyOf; rw [hValSup]; simp
            omega
          have hSupM1Eq : nftSupplyOf ctx.contractId m1.store = nftSupplyOf ctx.contractId state.store := by
            have ha : nftSupplyOf ctx.contractId m1.store = nftSupplyOf ctx.contractId s1Store :=
              nftSupplyOf_congr (hM1Slots _
                (by intro h; cases congrArg Host.Storage.Slot.durability h)
                (by intro h; cases congrArg Host.Storage.Slot.durability h))
            have hb : nftSupplyOf ctx.contractId s1Store = nftSupplyOf ctx.contractId state.store :=
              nftSupplyOf_congr (hPutCnt.2.2 _ (by
                intro h; exact tokenIdCounterKey_ne_totalSupplyKey (congrArg Host.Storage.Slot.key h).symm))
            exact ha.trans hb
          rw [hNextSup, hSupEq, hSupM1Eq]
        exact ⟨hCurEq, by omega, by dsimp only; rw [hCntM2, hCntS1], hOwnNoneBefore,
          hOwnM2, hBalM2, hSupM2⟩

/-! ## Concrete Non-Vacuity Witness -/

private def nftContract : Auth.ContractId := 20#256
private def aliceId : BitVec 256 := 1#256
private def bobId : BitVec 256 := 2#256
private def controllerId : BitVec 256 := 3#256
private def alice : StellarAsset.Address := .account aliceId
private def bob : StellarAsset.Address := .account bobId
private def controller : StellarAsset.Address := .account controllerId

private def nftCtx : LedgerState.Context :=
  { storage := ⟨nftContract, fun _ => some .readWrite, 100, 100⟩
    time := { sequence := 100, maxLiveUntil := 10000 }
    source := aliceId }

private def nftInv : Auth.Invocation RuntimeVal := ⟨nftContract, "nft_tx", []⟩
private def nftGrant : Auth.Tree RuntimeVal := .node nftInv []

private def nftInitState : LedgerState.State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start aliceId nftInv [nftGrant]
    contractTtl := fun _ => none
    events := #[] }

/-- End-to-end concrete non-vacuity witness exercising `sequentialMint`, `approve`,
`transferFrom` (clearing approval), and controller-gated `privilegedBurn` (`PositionNft::burn`). -/
theorem nonFungibleToken_end_to_end_witness :
    ∃ s1 s2 s3 s4,
      sequentialMint nftCtx nftInitState alice = .ok (0, s1) ∧
      approve nftCtx s1 alice bob 0 500 = .ok s2 ∧
      transferFrom nftCtx
        { s2 with auth := SourceAccountAuth.State.start bobId nftInv [nftGrant] }
        bob alice bob 0 = .ok s3 ∧
      approvalEntryOf nftCtx.contractId nftCtx.time s3.store 0 = none ∧
      ownerOfSlot nftCtx.contractId s3.store 0 = some bob ∧
      privilegedBurn nftCtx
        { s3 with auth := SourceAccountAuth.State.start controllerId nftInv [nftGrant] }
        controller 0 = .ok s4 ∧
      ownerOfSlot nftCtx.contractId s4.store 0 = none ∧
      nftBalOf nftCtx.contractId s4.store bob = 0 ∧
      nftSupplyOf nftCtx.contractId s4.store = 0 ∧
      counterOf nftCtx.contractId s4.store = 1 := by
  have hTtlPers : nftCtx.storage.ttlForNewEntry .persistent = some 100 := rfl
  have hTtlTemp : nftCtx.storage.ttlForNewEntry .temporary = some 100 := rfl
  have hTtlInst : nftCtx.storage.ttlForNewEntry .instance = none := rfl
  have hTimeSeq : nftCtx.time.sequence = 100 := rfl
  have hTimeMax : nftCtx.time.maxLiveUntil = 10000 := rfl
  have hSlotEq : ∀ dur k,
      (⟨nftCtx.contractId, dur, k⟩ : Host.Storage.Slot Auth.ContractId RuntimeVal) =
        nftCtx.storage.slot dur k := fun _ _ => rfl
  have hEnf : ∀ slot, Host.Storage.enforce nftCtx.storage slot .readOnly = .ok () ∧
      Host.Storage.enforce nftCtx.storage slot .readWrite = .ok () := by
    intro slot; simp [nftCtx, Host.Storage.enforce, Host.Storage.Access.permits]
  have hCntNeSup : nftCtx.storage.slot .instance totalSupplyKey ≠
      nftCtx.storage.slot .instance tokenIdCounterKey := by
    intro h; exact tokenIdCounterKey_ne_totalSupplyKey (congrArg Host.Storage.Slot.key h).symm
  have hOwnNeBalA : nftCtx.storage.slot .persistent (ownerKey 0) ≠
      nftCtx.storage.slot .persistent (balanceKey alice) := by
    intro h; exact ownerKey_ne_balanceKey 0 alice (congrArg Host.Storage.Slot.key h)
  have hOwnNeBalB : nftCtx.storage.slot .persistent (ownerKey 0) ≠
      nftCtx.storage.slot .persistent (balanceKey bob) := by
    intro h; exact ownerKey_ne_balanceKey 0 bob (congrArg Host.Storage.Slot.key h)
  have hBalANeB : nftCtx.storage.slot .persistent (balanceKey bob) ≠
      nftCtx.storage.slot .persistent (balanceKey alice) := by
    intro h
    have hEq := balanceKey_injective (congrArg Host.Storage.Slot.key h)
    simp [alice, bob, aliceId, bobId] at hEq
  have hPersNeInst : ∀ kp ki,
      nftCtx.storage.slot .persistent kp ≠ nftCtx.storage.slot .instance ki := by
    intro _ _ h; cases congrArg Host.Storage.Slot.durability h
  have hPersNeTemp : ∀ kp kt,
      nftCtx.storage.slot .persistent kp ≠ nftCtx.storage.slot .temporary kt := by
    intro _ _ h; cases congrArg Host.Storage.Slot.durability h
  have hInstNeTemp : ∀ ki kt,
      nftCtx.storage.slot .instance ki ≠ nftCtx.storage.slot .temporary kt := by
    intro _ _ h; cases congrArg Host.Storage.Slot.durability h
  have hAppNeForAll : nftCtx.storage.slot .temporary (approvalForAllKey alice bob) ≠
      nftCtx.storage.slot .temporary (approvalKey 0) := by
    intro h; exact approvalKey_ne_approvalForAllKey 0 alice bob (congrArg Host.Storage.Slot.key h).symm
  have hAuthA : SourceAccountAuth.authorize
      (SourceAccountAuth.State.start aliceId nftInv [nftGrant]) aliceId .current =
      .ok ⟨aliceId, [nftInv], [⟨nftGrant, [[]], [⟨nftInv, some []⟩]⟩], []⟩ := rfl
  have hAuthB : SourceAccountAuth.authorize
      (SourceAccountAuth.State.start bobId nftInv [nftGrant]) bobId .current =
      .ok ⟨bobId, [nftInv], [⟨nftGrant, [[]], [⟨nftInv, some []⟩]⟩], []⟩ := rfl
  have hAuthC : SourceAccountAuth.authorize
      (SourceAccountAuth.State.start controllerId nftInv [nftGrant]) controllerId .current =
      .ok ⟨controllerId, [nftInv], [⟨nftGrant, [[]], [⟨nftInv, some []⟩]⟩], []⟩ := rfl
  let s1Store := Host.Storage.updateSlot
    (Host.Storage.updateSlot
      (Host.Storage.updateSlot
        (Host.Storage.updateSlot (fun _ => none)
          (nftCtx.storage.slot .instance tokenIdCounterKey) (some ⟨encodeU32 1, none⟩))
        (nftCtx.storage.slot .persistent (balanceKey alice)) (some ⟨encodeU32 1, some 100⟩))
      (nftCtx.storage.slot .persistent (ownerKey 0)) (some ⟨alice.value, some 100⟩))
    (nftCtx.storage.slot .instance totalSupplyKey) (some ⟨encodeU32 1, none⟩)
  let s1 : LedgerState.State :=
    { nftInitState with
      store := s1Store
      events := SDK.Events.publish nftInitState.events nftCtx.contractId
        [.symbol "mint".toUTF8, alice.value] (encodeU32 0) }
  have hs1Ok : sequentialMint nftCtx nftInitState alice = .ok (0, s1) := by
    simp [sequentialMint, incrementTokenId, nextTokenId, mintWithId, updateCore,
      creditAndSetOwner, increaseBalance, balance, incrementTotalSupply, totalSupply,
      nftInitState, s1Store, s1,
      SDK.Storage.get_spec, SDK.Storage.has_spec, SDK.Storage.set_spec,
      Host.Storage.has_contract_data_spec, Host.Storage.put_contract_data_spec,
      (hEnf _).1, (hEnf _).2,
      tokenIdCounterCodec, ownerCodec, balanceCodec, totalSupplyCodec,
      Host.Storage.valueAt,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _),
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ hOwnNeBalA,
      Host.Storage.update_slot_other _ _ _ _ hCntNeSup,
      hTtlInst, hTtlPers,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, Except.mapError]
  let s2Store := Host.Storage.updateSlot s1Store
    (nftCtx.storage.slot .temporary (approvalKey 0))
    (some ⟨encodeApprovalData ⟨bob, 500⟩, some 100⟩)
  let authedA : SourceAccountAuth.State :=
    ⟨aliceId, [nftInv], [⟨nftGrant, [[]], [⟨nftInv, some []⟩]⟩], []⟩
  let s2 : LedgerState.State :=
    { s1 with
      auth := authedA
      store := s2Store
      events := SDK.Events.publish s1.events nftCtx.contractId
        [.symbol "approve".toUTF8, alice.value, encodeU32 0]
        (.vector [bob.value, encodeU32 500]) }
  have hs1Own0 : s1Store (nftCtx.storage.slot .persistent (ownerKey 0)) =
      some ⟨alice.value, some 100⟩ := by
    dsimp only [s1Store]
    rw [Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _), Host.Storage.update_slot_same]
  have hs1App0 : s1Store (nftCtx.storage.slot .temporary (approvalKey 0)) = none := by
    dsimp only [s1Store]
    rw [Host.Storage.update_slot_other _ _ _ _ (hInstNeTemp _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeTemp _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeTemp _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hInstNeTemp _ _).symm]
  have hs1ForAll : ∀ o op,
      s1Store (nftCtx.storage.slot .temporary (approvalForAllKey o op)) = none := by
    intro o op
    dsimp only [s1Store]
    rw [Host.Storage.update_slot_other _ _ _ _ (hInstNeTemp _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeTemp _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeTemp _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hInstNeTemp _ _).symm]
  have hAuthS1 : LedgerState.authorizeAddress nftCtx s1 alice.toStrKey .current =
      .ok { s1 with auth := authedA } := by
    simp [LedgerState.authorizeAddress, s1, nftInitState, alice, StellarAsset.Address.toStrKey,
      hAuthA, authedA, Except.map, Except.mapError]
  have hs2Ok : approve nftCtx s1 alice bob 0 500 = .ok s2 := by
    unfold approve
    rw [hAuthS1]
    simp [ownerOf, isApprovedForAll, s1, s2, s2Store, authedA,
      SDK.Storage.get_spec, SDK.Storage.set_spec, Host.Storage.put_contract_data_spec,
      (hEnf _).1, (hEnf _).2, ownerCodec, approvalForAllCodec, approvalCodec,
      Host.Storage.valueAt, hs1Own0, hs1ForAll, hs1App0,
      hTtlTemp, hTimeSeq, hTimeMax,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, Except.mapError]
  let s2Bob := { s2 with auth := SourceAccountAuth.State.start bobId nftInv [nftGrant] }
  let s3Store := Host.Storage.updateSlot
    (Host.Storage.updateSlot
      (Host.Storage.updateSlot
        (Host.Storage.updateSlot s2Store
          (nftCtx.storage.slot .persistent (balanceKey alice)) (some ⟨encodeU32 0, some 100⟩))
        (nftCtx.storage.slot .temporary (approvalKey 0)) none)
      (nftCtx.storage.slot .persistent (balanceKey bob)) (some ⟨encodeU32 1, some 100⟩))
    (nftCtx.storage.slot .persistent (ownerKey 0)) (some ⟨bob.value, some 100⟩)
  let authedB : SourceAccountAuth.State :=
    ⟨bobId, [nftInv], [⟨nftGrant, [[]], [⟨nftInv, some []⟩]⟩], []⟩
  let s3 : LedgerState.State :=
    { s2Bob with
      auth := authedB
      store := s3Store
      events := SDK.Events.publish s2Bob.events nftCtx.contractId
        [.symbol "transfer".toUTF8, alice.value, bob.value] (encodeU32 0) }
  have hs2Own0 : s2Store (nftCtx.storage.slot .persistent (ownerKey 0)) =
      some ⟨alice.value, some 100⟩ := by
    dsimp only [s2Store]
    rw [Host.Storage.update_slot_other _ _ _ _ (hPersNeTemp _ _), hs1Own0]
  have hs2App0 : s2Store (nftCtx.storage.slot .temporary (approvalKey 0)) =
      some ⟨encodeApprovalData ⟨bob, 500⟩, some 100⟩ := by
    dsimp only [s2Store]; rw [Host.Storage.update_slot_same]
  have hs2ForAll : s2Store (nftCtx.storage.slot .temporary (approvalForAllKey alice bob)) = none := by
    dsimp only [s2Store]
    rw [Host.Storage.update_slot_other _ _ _ _ hAppNeForAll, hs1ForAll]
  have hs2BalA : s2Store (nftCtx.storage.slot .persistent (balanceKey alice)) =
      some ⟨encodeU32 1, some 100⟩ := by
    dsimp only [s2Store, s1Store]
    rw [Host.Storage.update_slot_other _ _ _ _ (hPersNeTemp _ _),
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _),
      Host.Storage.update_slot_other _ _ _ _ hOwnNeBalA.symm,
      Host.Storage.update_slot_same]
  have hs2BalB : s2Store (nftCtx.storage.slot .persistent (balanceKey bob)) = none := by
    dsimp only [s2Store, s1Store]
    rw [Host.Storage.update_slot_other _ _ _ _ (hPersNeTemp _ _),
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _),
      Host.Storage.update_slot_other _ _ _ _ hOwnNeBalB.symm,
      Host.Storage.update_slot_other _ _ _ _ hBalANeB,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _)]
  have hAuthS2Bob : LedgerState.authorizeAddress nftCtx s2Bob bob.toStrKey .current =
      .ok { s2Bob with auth := authedB } := by
    simp [LedgerState.authorizeAddress, s2Bob, s2, s1, nftInitState, bob,
      StellarAsset.Address.toStrKey, hAuthB, authedB, Except.map, Except.mapError]
  have hs3Ok : transferFrom nftCtx s2Bob bob alice bob 0 = .ok s3 := by
    unfold transferFrom
    rw [hAuthS2Bob]
    have hs2Store : s2.store = s2Store := rfl
    simp [checkSpenderApproval, isAuthorizedSpender, getApproved,
      getApprovalEntry, activeApproval, ownerOf, isApprovedForAll,
      updateCore, debitAndClearApproval, creditAndSetOwner, decreaseBalance, increaseBalance,
      balance, s2Bob, hs2Store, authedB, s3Store, s3,
      SDK.Storage.get_spec, SDK.Storage.set_spec, SDK.Storage.remove_spec,
      Host.Storage.put_contract_data_spec, Host.Storage.del_contract_data_spec,
      (hEnf _).1, (hEnf _).2,
      ownerCodec, approvalCodec, approvalForAllCodec, balanceCodec,
      Host.Storage.valueAt, hs2Own0, hs2App0, hs2ForAll, hs2BalA, hs2BalB,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeTemp _ _),
      Host.Storage.update_slot_other _ _ _ _ hBalANeB,
      Host.Storage.update_slot_other _ _ _ _ hOwnNeBalB,
      Host.Storage.update_slot_other _ _ _ _ hOwnNeBalA,
      hTtlPers, hTimeSeq,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, Except.mapError]
  have hS3AppNone : approvalEntryOf nftCtx.contractId nftCtx.time s3.store 0 = none :=
    (transfer_clears_approval.2 bob hs3Ok).2
  have hs3Own0 : s3Store (nftCtx.storage.slot .persistent (ownerKey 0)) =
      some ⟨bob.value, some 100⟩ := by
    dsimp only [s3Store]; rw [Host.Storage.update_slot_same]
  have hS3OwnProj : ownerOfSlot nftCtx.contractId s3.store 0 = some bob := by
    dsimp only [ownerOfSlot, Host.Storage.valueAt, s3]
    rw [hSlotEq, hs3Own0]; simp
  have hs3BalB : s3Store (nftCtx.storage.slot .persistent (balanceKey bob)) =
      some ⟨encodeU32 1, some 100⟩ := by
    dsimp only [s3Store]
    rw [Host.Storage.update_slot_other _ _ _ _ hOwnNeBalB.symm, Host.Storage.update_slot_same]
  have hs3Sup : s3Store (nftCtx.storage.slot .instance totalSupplyKey) =
      some ⟨encodeU32 1, none⟩ := by
    dsimp only [s3Store, s2Store, s1Store]
    rw [Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hInstNeTemp _ _),
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hInstNeTemp _ _),
      Host.Storage.update_slot_same]
  have hs3Cnt : s3Store (nftCtx.storage.slot .instance tokenIdCounterKey) =
      some ⟨encodeU32 1, none⟩ := by
    dsimp only [s3Store, s2Store, s1Store]
    rw [Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hInstNeTemp _ _),
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hInstNeTemp _ _),
      Host.Storage.update_slot_other _ _ _ _ hCntNeSup.symm,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _).symm,
      Host.Storage.update_slot_same]
  let s3Ctrl := { s3 with auth := SourceAccountAuth.State.start controllerId nftInv [nftGrant] }
  let s4Store := Host.Storage.updateSlot
    (Host.Storage.updateSlot
      (Host.Storage.updateSlot
        (Host.Storage.updateSlot s3Store
          (nftCtx.storage.slot .persistent (balanceKey bob)) (some ⟨encodeU32 0, some 100⟩))
        (nftCtx.storage.slot .temporary (approvalKey 0)) none)
      (nftCtx.storage.slot .persistent (ownerKey 0)) none)
    (nftCtx.storage.slot .instance totalSupplyKey) (some ⟨encodeU32 0, none⟩)
  let authedC : SourceAccountAuth.State :=
    ⟨controllerId, [nftInv], [⟨nftGrant, [[]], [⟨nftInv, some []⟩]⟩], []⟩
  let s4 : LedgerState.State :=
    { s3Ctrl with
      auth := authedC
      store := s4Store
      events := SDK.Events.publish s3Ctrl.events nftCtx.contractId
        [.symbol "burn".toUTF8, bob.value] (encodeU32 0) }
  have hAuthS3Ctrl : LedgerState.authorizeAddress nftCtx s3Ctrl controller.toStrKey .current =
      .ok { s3Ctrl with auth := authedC } := by
    simp [LedgerState.authorizeAddress, s3Ctrl, s3, s2Bob, s2, s1, nftInitState, controller,
      StellarAsset.Address.toStrKey, hAuthC, authedC, Except.map, Except.mapError]
  have hs4Ok : privilegedBurn nftCtx s3Ctrl controller 0 = .ok s4 := by
    unfold privilegedBurn
    rw [hAuthS3Ctrl]
    have hs3Store : s3.store = s3Store := rfl
    simp [ownerOf, updateCore, debitAndClearApproval, removeOwner,
      decreaseBalance, balance, decrementTotalSupply, totalSupply,
      s3Ctrl, hs3Store, authedC, s4Store, s4,
      SDK.Storage.get_spec, SDK.Storage.set_spec, SDK.Storage.remove_spec,
      Host.Storage.put_contract_data_spec, Host.Storage.del_contract_data_spec,
      (hEnf _).1, (hEnf _).2,
      ownerCodec, balanceCodec, approvalCodec, totalSupplyCodec,
      Host.Storage.valueAt, hs3Own0, hs3BalB, hs3Sup,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hInstNeTemp _ _),
      hTtlPers, hTtlInst,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, Except.mapError]
  have hBurnEff := (burn_removes_owner_clears_approval_and_decrements_supply
    (ctx := nftCtx) (state := s3Ctrl) (next := s4) (fromAddr := bob) (controller := controller)
    (tokenId := 0)).2 hs4Ok
  have hS4OwnNone : ownerOfSlot nftCtx.contractId s4.store 0 = none := by
    obtain ⟨_, _, _, hNone, _⟩ := hBurnEff; exact hNone
  have hS4BalB : nftBalOf nftCtx.contractId s4.store bob = 0 := by
    dsimp only [nftBalOf, Host.Storage.valueAt, s4, s4Store]
    rw [hSlotEq, Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _),
      Host.Storage.update_slot_other _ _ _ _ hOwnNeBalB.symm,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeTemp _ _),
      Host.Storage.update_slot_same]
    simp
  have hS4Sup : nftSupplyOf nftCtx.contractId s4.store = 0 := by
    dsimp only [nftSupplyOf, Host.Storage.valueAt, s4, s4Store]
    rw [hSlotEq, Host.Storage.update_slot_same]; simp
  have hS4Cnt : counterOf nftCtx.contractId s4.store = 1 := by
    dsimp only [counterOf, Host.Storage.valueAt, s4, s4Store]
    rw [hSlotEq, Host.Storage.update_slot_other _ _ _ _ hCntNeSup.symm,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hInstNeTemp _ _),
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInst _ _).symm, hs3Cnt]
    simp
  exact ⟨s1, s2, s3, s4, hs1Ok, hs2Ok, hs3Ok, hS3AppNone, hS3OwnProj, hs4Ok,
    hS4OwnNone, hS4BalB, hS4Sup, hS4Cnt⟩

#assert_module_standard_axioms

end SorobanLean.OpenZeppelin.NonFungibleToken
