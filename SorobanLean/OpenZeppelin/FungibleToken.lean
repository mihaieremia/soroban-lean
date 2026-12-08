import SorobanLean.Host.StellarAsset
import SorobanLean.SDK.Address
import SorobanLean.SDK.Events
import SorobanLean.SDK.Storage
import SorobanLean.ProofAudit

/-!
# OpenZeppelin Stellar `0.8.0` SEP-41 FungibleToken Model

Formal host-storage model of `stellar-tokens` `0.8.0` `fungible` (`Base` + `TotalSupply` +
`Burnable` + `Capped` + `AllowList` / `BlockList`) over `LedgerState.Context` and
`LedgerState.State`:
- `.persistent`: `Balance(Address)` (`i128`, default `0`), `TotalSupply` (`i128`, default `0`),
  `Allowed(Address)` (`Unit`), `Blocked(Address)` (`Unit`)
- `.temporary`: `Allowance(AllowanceKey { owner, spender })` (`AllowanceData`, returning `0`
  when absent or `liveUntilLedger < ctx.time.sequence`)
- `.instance`: `Cap` (`i128`), `Meta` (`Metadata`)
-/

namespace SorobanLean.OpenZeppelin.FungibleToken

open SorobanLean.Host
open SorobanLean.SDK
open SacContractBalance (checkField decodeSigned128)

/-! ## Constants, Bounds, and Contract Error Codes (`stellar-tokens` `0.8.0`) -/

def maxI128 : Int := 2 ^ 127 - 1
def minI128 : Int := -(2 ^ 127)

abbrev FitsI128 (amount : Int) : Prop := SacContractBalance.Fits amount

theorem fitsI128_iff (amount : Int) :
    FitsI128 amount ↔ minI128 ≤ amount ∧ amount ≤ maxI128 := by
  unfold FitsI128 SacContractBalance.Fits minI128 maxI128
  omega

def dayInLedgers : UInt32 := 17280
def balanceExtendAmount : UInt32 := 30 * 17280
def balanceTtlThreshold : UInt32 := 29 * 17280
def allowBlockExtendAmount : UInt32 := 30 * 17280
def allowBlockTtlThreshold : UInt32 := 29 * 17280
def totalSupplyExtendAmount : UInt32 := 30 * 17280
def totalSupplyTtlThreshold : UInt32 := 29 * 17280
def instanceExtendAmount : UInt32 := 7 * 17280
def instanceTtlThreshold : UInt32 := 6 * 17280

/-- `FungibleTokenError` variants (`100..114`) from `stellar-tokens` `0.8.0`. -/
def insufficientBalance : HostError := .contractError 100
def insufficientAllowance : HostError := .contractError 101
def invalidLiveUntilLedger : HostError := .contractError 102
def lessThanZero : HostError := .contractError 103
def mathOverflow : HostError := .contractError 104
def unsetMetadata : HostError := .contractError 105
def exceededCap : HostError := .contractError 106
def invalidCap : HostError := .contractError 107
def capNotSet : HostError := .contractError 108
def userNotAllowed : HostError := .contractError 113
def userBlocked : HostError := .contractError 114

/-! ## Storage Data Structures, Keys, and Codecs -/

structure AllowanceData where
  amount : Int
  liveUntilLedger : UInt32
  deriving DecidableEq, Repr

structure Metadata where
  decimals : UInt32
  name : ByteArray
  symbol : ByteArray
  deriving DecidableEq

def metaKey : RuntimeVal := .vector [.symbol "Meta".toUTF8]

def balanceKey (account : StellarAsset.Address) : RuntimeVal :=
  .vector [.symbol "Balance".toUTF8, account.value]

def allowanceKey (owner spender : StellarAsset.Address) : RuntimeVal :=
  .vector [.symbol "Allowance".toUTF8,
    .map [(.symbol "owner".toUTF8, owner.value), (.symbol "spender".toUTF8, spender.value)]]

def totalSupplyKey : RuntimeVal := .vector [.symbol "TotalSupply".toUTF8]

def capKey : RuntimeVal := .vector [.symbol "Cap".toUTF8]

def allowedKey (user : StellarAsset.Address) : RuntimeVal :=
  .vector [.symbol "Allowed".toUTF8, user.value]

def blockedKey (user : StellarAsset.Address) : RuntimeVal :=
  .vector [.symbol "Blocked".toUTF8, user.value]

theorem address_value_injective {a b : StellarAsset.Address} (h : a.value = b.value) : a = b := by
  cases a <;> cases b <;> simp [StellarAsset.Address.value] at h <;> simp [h]

theorem balanceKey_injective {a b : StellarAsset.Address} (h : balanceKey a = balanceKey b) :
    a = b := by
  simp only [balanceKey, RuntimeVal.vector.injEq, List.cons.injEq, and_true, true_and] at h
  exact address_value_injective h

theorem allowanceKey_injective {o₁ s₁ o₂ s₂ : StellarAsset.Address}
    (h : allowanceKey o₁ s₁ = allowanceKey o₂ s₂) : o₁ = o₂ ∧ s₁ = s₂ := by
  simp only [allowanceKey, RuntimeVal.vector.injEq, List.cons.injEq, RuntimeVal.map.injEq,
    Prod.mk.injEq, and_true, true_and] at h
  exact ⟨address_value_injective h.1, address_value_injective h.2⟩

theorem balanceKey_ne_totalSupplyKey (a : StellarAsset.Address) :
    balanceKey a ≠ totalSupplyKey := by
  simp [balanceKey, totalSupplyKey]

theorem allowanceSlot_ne_nonceSlot (ctx : LedgerState.StorageContext)
    (owner spender : StellarAsset.Address) (key : AuthNonce.Key) :
    ctx.slot .temporary (allowanceKey owner spender) ≠ LedgerState.nonceSlot key := by
  intro h
  have hKey := congrArg Host.Storage.Slot.key h
  have hNe : "Allowance".toByteArray ≠ "LedgerKeyNonce".toByteArray := by decide
  simp [Host.Storage.Context.slot, allowanceKey, LedgerState.nonceSlot,
    LedgerState.nonceKeyVal] at hKey

def encodeI128 (v : Int) : RuntimeVal := StellarAsset.intValue v

@[simp] theorem decodeSigned128_encodeI128 (v : Int) (fits : FitsI128 v) :
    decodeSigned128 (encodeI128 v) = .ok v := by
  have hEq : (BitVec.ofInt 128 v).toInt = v :=
    BitVec.toInt_ofInt_eq_self (by decide) fits.1 fits.2
  simp [encodeI128, StellarAsset.intValue, decodeSigned128, hEq]

theorem decodeSigned128_fits {raw : RuntimeVal} {v : Int}
    (h : decodeSigned128 raw = .ok v) : FitsI128 v := by
  cases raw with
  | int128 sign bits =>
    cases sign <;> simp [decodeSigned128] at h
    subst v
    exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩
  | _ => simp [decodeSigned128] at h

def encodeAllowanceData (d : AllowanceData) : RuntimeVal :=
  .map [(.symbol "amount".toUTF8, encodeI128 d.amount),
    (.symbol "live_until_ledger".toUTF8, .u32 d.liveUntilLedger.toBitVec)]

def decodeAllowanceData (raw : RuntimeVal) : Except HostError AllowanceData := do
  let .map fields := raw | throw HostError.unexpectedType
  let [(a, amtRaw), (b, expRaw)] := fields | throw (.hostError 4 9)
  checkField "amount" a
  checkField "live_until_ledger" b
  let amt ← decodeSigned128 amtRaw
  let .u32 exp := expRaw | throw HostError.unexpectedType
  return ⟨amt, UInt32.ofBitVec exp⟩

@[simp] theorem decodeAllowanceData_encode (d : AllowanceData) (fits : FitsI128 d.amount) :
    decodeAllowanceData (encodeAllowanceData d) = .ok d := by
  cases d
  simp [encodeAllowanceData, decodeAllowanceData, checkField, decodeSigned128_encodeI128 _ fits,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem decodeAllowanceData_fits {raw : RuntimeVal} {d : AllowanceData}
    (h : decodeAllowanceData raw = .ok d) : FitsI128 d.amount := by
  unfold decodeAllowanceData at h
  cases raw with
  | map fields =>
    rcases fields with _ | ⟨⟨a, amtRaw⟩, _ | ⟨⟨b, expRaw⟩, _ | _⟩⟩ <;> try (simp at h; done)
    obtain ⟨_, _, h⟩ := successfulBind h
    obtain ⟨_, _, h⟩ := successfulBind h
    obtain ⟨amt, hAmt, h⟩ := successfulBind h
    cases expRaw <;> simp [Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
    cases h
    exact decodeSigned128_fits hAmt
  | _ => simp at h

def encodeMetadata (m : Metadata) : RuntimeVal :=
  .map [(.symbol "decimals".toUTF8, .u32 m.decimals.toBitVec),
    (.symbol "name".toUTF8, .string m.name),
    (.symbol "symbol".toUTF8, .string m.symbol)]

def decodeMetadata (raw : RuntimeVal) : Except HostError Metadata := do
  let .map fields := raw | throw HostError.unexpectedType
  let [(dKey, dVal), (nKey, nVal), (sKey, sVal)] := fields | throw (.hostError 4 9)
  checkField "decimals" dKey
  checkField "name" nKey
  checkField "symbol" sKey
  let .u32 dec := dVal | throw HostError.unexpectedType
  let .string nm := nVal | throw HostError.unexpectedType
  let .string sym := sVal | throw HostError.unexpectedType
  return ⟨UInt32.ofBitVec dec, nm, sym⟩

@[simp] theorem decodeMetadata_encode (m : Metadata) :
    decodeMetadata (encodeMetadata m) = .ok m := by
  cases m
  simp [encodeMetadata, decodeMetadata, checkField, Bind.bind, Except.bind, Pure.pure, Except.pure]

def balanceCodec : SDK.Storage.Codec StellarAsset.Address RuntimeVal Int RuntimeVal HostError where
  encodeKey := balanceKey
  encodeValue := encodeI128
  decodeValue := decodeSigned128

def allowanceCodec :
    SDK.Storage.Codec (StellarAsset.Address × StellarAsset.Address) RuntimeVal
      AllowanceData RuntimeVal HostError where
  encodeKey p := allowanceKey p.1 p.2
  encodeValue := encodeAllowanceData
  decodeValue := decodeAllowanceData

def totalSupplyCodec : SDK.Storage.Codec Unit RuntimeVal Int RuntimeVal HostError where
  encodeKey _ := totalSupplyKey
  encodeValue := encodeI128
  decodeValue := decodeSigned128

def capCodec : SDK.Storage.Codec Unit RuntimeVal Int RuntimeVal HostError where
  encodeKey _ := capKey
  encodeValue := encodeI128
  decodeValue := decodeSigned128

def metadataCodec : SDK.Storage.Codec Unit RuntimeVal Metadata RuntimeVal HostError where
  encodeKey _ := metaKey
  encodeValue := encodeMetadata
  decodeValue := decodeMetadata

def allowedCodec : SDK.Storage.Codec StellarAsset.Address RuntimeVal Unit RuntimeVal HostError where
  encodeKey := allowedKey
  encodeValue _ := .void
  decodeValue
    | .void => .ok ()
    | _ => .error HostError.unexpectedType

def blockedCodec : SDK.Storage.Codec StellarAsset.Address RuntimeVal Unit RuntimeVal HostError where
  encodeKey := blockedKey
  encodeValue _ := .void
  decodeValue
    | .void => .ok ()
    | _ => .error HostError.unexpectedType

def ofSdkStorageError : SDK.Storage.Error HostError → HostError
  | .host e => HostError.ofStorageError e
  | .conversion e => e

/-! ## Decoded Store Projections (for Conservation & Framing Reasoning) -/

def balOf (contractId : Auth.ContractId) (store : LedgerState.Store)
    (account : StellarAsset.Address) : Int :=
  match Host.Storage.valueAt store ⟨contractId, .persistent, balanceKey account⟩ with
  | some raw =>
    match decodeSigned128 raw with
    | .ok v => v
    | .error _ => 0
  | none => 0

def supplyOf (contractId : Auth.ContractId) (store : LedgerState.Store) : Int :=
  match Host.Storage.valueAt store ⟨contractId, .persistent, totalSupplyKey⟩ with
  | some raw =>
    match decodeSigned128 raw with
    | .ok v => v
    | .error _ => 0
  | none => 0

def activeAllowanceData (time : Host.Storage.LedgerTime) : Option AllowanceData → AllowanceData
  | none => ⟨0, 0⟩
  | some d => if d.liveUntilLedger < time.sequence then ⟨0, 0⟩ else d

def allowanceDataOf (contractId : Auth.ContractId) (time : Host.Storage.LedgerTime)
    (store : LedgerState.Store) (owner spender : StellarAsset.Address) : AllowanceData :=
  match Host.Storage.valueAt store ⟨contractId, .temporary, allowanceKey owner spender⟩ with
  | some raw =>
    match decodeAllowanceData raw with
    | .ok d => activeAllowanceData time (some d)
    | .error _ => ⟨0, 0⟩
  | none => ⟨0, 0⟩

def allowanceOf (contractId : Auth.ContractId) (time : Host.Storage.LedgerTime)
    (store : LedgerState.Store) (owner spender : StellarAsset.Address) : Int :=
  (allowanceDataOf contractId time store owner spender).amount

def capOf (contractId : Auth.ContractId) (store : LedgerState.Store) : Option Int :=
  match Host.Storage.valueAt store ⟨contractId, .instance, capKey⟩ with
  | some raw =>
    match decodeSigned128 raw with
    | .ok v => some v
    | .error _ => none
  | none => none

theorem balOf_congr {contractId : Auth.ContractId} {s₁ s₂ : LedgerState.Store}
    {account : StellarAsset.Address}
    (h : s₁ ⟨contractId, .persistent, balanceKey account⟩ =
         s₂ ⟨contractId, .persistent, balanceKey account⟩) :
    balOf contractId s₁ account = balOf contractId s₂ account := by
  simp [balOf, Host.Storage.valueAt, h]

theorem supplyOf_congr {contractId : Auth.ContractId} {s₁ s₂ : LedgerState.Store}
    (h : s₁ ⟨contractId, .persistent, totalSupplyKey⟩ =
         s₂ ⟨contractId, .persistent, totalSupplyKey⟩) :
    supplyOf contractId s₁ = supplyOf contractId s₂ := by
  simp [supplyOf, Host.Storage.valueAt, h]

theorem allowanceDataOf_congr {contractId : Auth.ContractId} {time : Host.Storage.LedgerTime}
    {s₁ s₂ : LedgerState.Store} {owner spender : StellarAsset.Address}
    (h : s₁ ⟨contractId, .temporary, allowanceKey owner spender⟩ =
         s₂ ⟨contractId, .temporary, allowanceKey owner spender⟩) :
    allowanceDataOf contractId time s₁ owner spender =
      allowanceDataOf contractId time s₂ owner spender := by
  simp [allowanceDataOf, Host.Storage.valueAt, h]

theorem allowanceOf_congr {contractId : Auth.ContractId} {time : Host.Storage.LedgerTime}
    {s₁ s₂ : LedgerState.Store} {owner spender : StellarAsset.Address}
    (h : s₁ ⟨contractId, .temporary, allowanceKey owner spender⟩ =
         s₂ ⟨contractId, .temporary, allowanceKey owner spender⟩) :
    allowanceOf contractId time s₁ owner spender =
      allowanceOf contractId time s₂ owner spender := by
  simp [allowanceOf, allowanceDataOf_congr h]

theorem capOf_congr {contractId : Auth.ContractId} {s₁ s₂ : LedgerState.Store}
    (h : s₁ ⟨contractId, .instance, capKey⟩ = s₂ ⟨contractId, .instance, capKey⟩) :
    capOf contractId s₁ = capOf contractId s₂ := by
  simp [capOf, Host.Storage.valueAt, h]

/-! ## OpenZeppelin `0.8.0` SEP-41 Queries, Policy Guards, and State Transitions -/

def balance (ctx : LedgerState.Context) (state : LedgerState.State)
    (account : StellarAsset.Address) : Except HostError Int := do
  let opt ← (SDK.Storage.get ctx.storage state.store .persistent balanceCodec account).mapError
    ofSdkStorageError
  return opt.getD 0

def allowanceData (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner spender : StellarAsset.Address) : Except HostError AllowanceData := do
  let opt ← (SDK.Storage.get ctx.storage state.store .temporary allowanceCodec
    (owner, spender)).mapError ofSdkStorageError
  return activeAllowanceData ctx.time opt

def allowance (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner spender : StellarAsset.Address) : Except HostError Int :=
  (allowanceData ctx state owner spender).map (·.amount)

def totalSupply (ctx : LedgerState.Context) (state : LedgerState.State) : Except HostError Int := do
  let opt ← (SDK.Storage.get ctx.storage state.store .persistent totalSupplyCodec ()).mapError
    ofSdkStorageError
  return opt.getD 0

def setCap (ctx : LedgerState.Context) (state : LedgerState.State) (cap : Int) :
    Except HostError LedgerState.State := do
  if cap < 0 then throw invalidCap
  if hFits : FitsI128 cap then
    let _ := hFits
    let store ← (SDK.Storage.set ctx.storage state.store .instance capCodec () cap).mapError
      HostError.ofStorageError
    return { state with store }
  else
    throw mathOverflow

def queryCap (ctx : LedgerState.Context) (state : LedgerState.State) : Except HostError Int := do
  let opt ← (SDK.Storage.get ctx.storage state.store .instance capCodec ()).mapError
    ofSdkStorageError
  match opt with
  | some cap => return cap
  | none => throw capNotSet

def checkCap (ctx : LedgerState.Context) (state : LedgerState.State)
    (amount currentSupply : Int) : Except HostError Unit := do
  let cap ← queryCap ctx state
  let sum := currentSupply + amount
  if hFits : FitsI128 sum then
    let _ := hFits
    if cap < sum then throw exceededCap else return ()
  else
    throw mathOverflow

def setMetadata (ctx : LedgerState.Context) (state : LedgerState.State)
    (decimals : UInt32) (name symbol : ByteArray) : Except HostError LedgerState.State := do
  let store ← (SDK.Storage.set ctx.storage state.store .instance metadataCodec ()
    ⟨decimals, name, symbol⟩).mapError HostError.ofStorageError
  return { state with store }

def getMetadata (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except HostError Metadata := do
  let opt ← (SDK.Storage.get ctx.storage state.store .instance metadataCodec ()).mapError
    ofSdkStorageError
  match opt with
  | some m => return m
  | none => throw unsetMetadata

/-! ### AllowList & BlockList Policy Helpers -/

def isAllowed (ctx : LedgerState.Context) (state : LedgerState.State)
    (user : StellarAsset.Address) : Except HostError Bool :=
  (SDK.Storage.has ctx.storage state.store .persistent allowedCodec user).mapError
    HostError.ofStorageError

def allowUser (ctx : LedgerState.Context) (state : LedgerState.State)
    (user : StellarAsset.Address) : Except HostError LedgerState.State := do
  if ← isAllowed ctx state user then
    return state
  else
    let store ← (SDK.Storage.set ctx.storage state.store .persistent allowedCodec user ()).mapError
      HostError.ofStorageError
    let events := SDK.Events.publish state.events ctx.contractId
      [.symbol "user_allowed".toUTF8, user.value] (.vector [])
    return { state with store, events }

def disallowUser (ctx : LedgerState.Context) (state : LedgerState.State)
    (user : StellarAsset.Address) : Except HostError LedgerState.State := do
  if ← isAllowed ctx state user then
    let store ← (SDK.Storage.remove ctx.storage state.store .persistent allowedCodec user).mapError
      HostError.ofStorageError
    let events := SDK.Events.publish state.events ctx.contractId
      [.symbol "user_disallowed".toUTF8, user.value] (.vector [])
    return { state with store, events }
  else
    return state

def requireAllowed (ctx : LedgerState.Context) (state : LedgerState.State)
    (user : StellarAsset.Address) : Except HostError Unit := do
  unless ← isAllowed ctx state user do
    throw userNotAllowed

def isBlocked (ctx : LedgerState.Context) (state : LedgerState.State)
    (user : StellarAsset.Address) : Except HostError Bool :=
  (SDK.Storage.has ctx.storage state.store .persistent blockedCodec user).mapError
    HostError.ofStorageError

def blockUser (ctx : LedgerState.Context) (state : LedgerState.State)
    (user : StellarAsset.Address) : Except HostError LedgerState.State := do
  if ← isBlocked ctx state user then
    return state
  else
    let store ← (SDK.Storage.set ctx.storage state.store .persistent blockedCodec user ()).mapError
      HostError.ofStorageError
    let events := SDK.Events.publish state.events ctx.contractId
      [.symbol "user_blocked".toUTF8, user.value] (.vector [])
    return { state with store, events }

def unblockUser (ctx : LedgerState.Context) (state : LedgerState.State)
    (user : StellarAsset.Address) : Except HostError LedgerState.State := do
  if ← isBlocked ctx state user then
    let store ← (SDK.Storage.remove ctx.storage state.store .persistent blockedCodec user).mapError
      HostError.ofStorageError
    let events := SDK.Events.publish state.events ctx.contractId
      [.symbol "user_unblocked".toUTF8, user.value] (.vector [])
    return { state with store, events }
  else
    return state

def requireNotBlocked (ctx : LedgerState.Context) (state : LedgerState.State)
    (user : StellarAsset.Address) : Except HostError Unit := do
  if ← isBlocked ctx state user then
    throw userBlocked

/-! ### Allowance, Balance Update, Supply Update, and Token Entrypoints -/

def setAllowance (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner spender : StellarAsset.Address) (amount : Int) (liveUntilLedger : UInt32) :
    Except HostError LedgerState.State := do
  if amount < 0 then throw lessThanZero
  if hFits : FitsI128 amount then
    let _ := hFits
    if ctx.time.maxLiveUntil < liveUntilLedger ||
        (0 < amount && liveUntilLedger < ctx.time.sequence) then
      throw invalidLiveUntilLedger
    let store ← (SDK.Storage.set ctx.storage state.store .temporary allowanceCodec
      (owner, spender) ⟨amount, liveUntilLedger⟩).mapError HostError.ofStorageError
    return { state with store }
  else
    throw mathOverflow

def approve (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner spender : StellarAsset.Address) (amount : Int) (liveUntilLedger : UInt32) :
    Except HostError LedgerState.State := do
  let authed ← LedgerState.authorizeAddress ctx state owner.toStrKey
  let updated ← setAllowance ctx authed owner spender amount liveUntilLedger
  let events := SDK.Events.publish updated.events ctx.contractId
    [.symbol "approve".toUTF8, owner.value, spender.value]
    (.vector [encodeI128 amount, .u32 liveUntilLedger.toBitVec])
  return { updated with events }

/-- `Base::spend_allowance` (`stellar-tokens-0.8.0/src/fungible/storage.rs:290-310`).
By default (`infiniteMax = false`), OpenZeppelin Stellar `0.8.0` SEP-41 always deducts
`current.amount - amount` when `0 < amount` (for SAC compatibility). Passing
`infiniteMax := true` additionally models ERC-20-style `maxI128` (`2^127 - 1`) non-deduction. -/
def spendAllowance (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner spender : StellarAsset.Address) (amount : Int)
    (infiniteMax : Bool := false) : Except HostError LedgerState.State := do
  if amount < 0 then throw lessThanZero
  let current ← allowanceData ctx state owner spender
  if current.amount < amount then throw insufficientAllowance
  if 0 < amount && !(infiniteMax && current.amount == maxI128) then
    setAllowance ctx state owner spender (current.amount - amount) current.liveUntilLedger
  else
    return state

def debitBalance (ctx : LedgerState.Context) (state : LedgerState.State)
    (fromAddr : StellarAsset.Address) (amount : Int) : Except HostError LedgerState.State := do
  let fromBal ← balance ctx state fromAddr
  if fromBal < amount then throw insufficientBalance
  let nextFrom := fromBal - amount
  if hFits : FitsI128 nextFrom then
    let _ := hFits
    let store ← (SDK.Storage.set ctx.storage state.store .persistent balanceCodec
      fromAddr nextFrom).mapError HostError.ofStorageError
    return { state with store }
  else
    throw mathOverflow

def creditBalance (ctx : LedgerState.Context) (state : LedgerState.State)
    (toAddr : StellarAsset.Address) (amount : Int) : Except HostError LedgerState.State := do
  let toBal ← balance ctx state toAddr
  let nextTo := toBal + amount
  if hFits : FitsI128 nextTo then
    let _ := hFits
    let store ← (SDK.Storage.set ctx.storage state.store .persistent balanceCodec
      toAddr nextTo).mapError HostError.ofStorageError
    return { state with store }
  else
    throw mathOverflow

/-- `Base::update` (`stellar-tokens-0.8.0/src/fungible/storage.rs:400-424`).
Reads `to` balance from the post-debit state so self-transfers (`from = to`) conserve balance. -/
def updateBalances (ctx : LedgerState.Context) (state : LedgerState.State)
    (fromOpt toOpt : Option StellarAsset.Address) (amount : Int) :
    Except HostError LedgerState.State := do
  if amount < 0 then throw lessThanZero
  let afterDebit ← match fromOpt with
    | none => pure state
    | some fromAddr => debitBalance ctx state fromAddr amount
  match toOpt with
  | none => return afterDebit
  | some toAddr => creditBalance ctx afterDebit toAddr amount

def increaseTotalSupply (ctx : LedgerState.Context) (state : LedgerState.State) (amount : Int) :
    Except HostError LedgerState.State := do
  if amount < 0 then throw lessThanZero
  let supply ← totalSupply ctx state
  let nextSupply := supply + amount
  if hFits : FitsI128 nextSupply then
    let _ := hFits
    let store ← (SDK.Storage.set ctx.storage state.store .persistent totalSupplyCodec
      () nextSupply).mapError HostError.ofStorageError
    return { state with store }
  else
    throw mathOverflow

def decreaseTotalSupply (ctx : LedgerState.Context) (state : LedgerState.State) (amount : Int) :
    Except HostError LedgerState.State := do
  if amount < 0 then throw lessThanZero
  let supply ← totalSupply ctx state
  if supply < amount then throw mathOverflow
  let nextSupply := supply - amount
  if hFits : FitsI128 nextSupply then
    let _ := hFits
    let store ← (SDK.Storage.set ctx.storage state.store .persistent totalSupplyCodec
      () nextSupply).mapError HostError.ofStorageError
    return { state with store }
  else
    throw mathOverflow

def transfer (ctx : LedgerState.Context) (state : LedgerState.State)
    (fromAddr toAddr : StellarAsset.Address) (amount : Int)
    (muxedId : Option (BitVec 64) := none) : Except HostError LedgerState.State := do
  let authed ← LedgerState.authorizeAddress ctx state fromAddr.toStrKey
  let updated ← updateBalances ctx authed (some fromAddr) (some toAddr) amount
  let events := SDK.Events.publish updated.events ctx.contractId
    [.symbol "transfer".toUTF8, fromAddr.value, toAddr.value]
    (StellarAsset.amountData amount muxedId)
  return { updated with events }

def transferFrom (ctx : LedgerState.Context) (state : LedgerState.State)
    (spender fromAddr toAddr : StellarAsset.Address) (amount : Int)
    (infiniteMax : Bool := false) : Except HostError LedgerState.State := do
  let authed ← LedgerState.authorizeAddress ctx state spender.toStrKey
  let spent ← spendAllowance ctx authed fromAddr spender amount infiniteMax
  let updated ← updateBalances ctx spent (some fromAddr) (some toAddr) amount
  let events := SDK.Events.publish updated.events ctx.contractId
    [.symbol "transfer".toUTF8, fromAddr.value, toAddr.value]
    (encodeI128 amount)
  return { updated with events }

def mint (ctx : LedgerState.Context) (state : LedgerState.State)
    (toAddr : StellarAsset.Address) (amount : Int) : Except HostError LedgerState.State := do
  let inc ← increaseTotalSupply ctx state amount
  let updated ← updateBalances ctx inc none (some toAddr) amount
  let events := SDK.Events.publish updated.events ctx.contractId
    [.symbol "mint".toUTF8, toAddr.value] (encodeI128 amount)
  return { updated with events }

def cappedMint (ctx : LedgerState.Context) (state : LedgerState.State)
    (toAddr : StellarAsset.Address) (amount : Int) : Except HostError LedgerState.State := do
  let supply ← totalSupply ctx state
  checkCap ctx state amount supply
  mint ctx state toAddr amount

def burn (ctx : LedgerState.Context) (state : LedgerState.State)
    (fromAddr : StellarAsset.Address) (amount : Int) : Except HostError LedgerState.State := do
  let authed ← LedgerState.authorizeAddress ctx state fromAddr.toStrKey
  let debited ← updateBalances ctx authed (some fromAddr) none amount
  let dec ← decreaseTotalSupply ctx debited amount
  let events := SDK.Events.publish dec.events ctx.contractId
    [.symbol "burn".toUTF8, fromAddr.value] (encodeI128 amount)
  return { dec with events }

def burnFrom (ctx : LedgerState.Context) (state : LedgerState.State)
    (spender fromAddr : StellarAsset.Address) (amount : Int)
    (infiniteMax : Bool := false) : Except HostError LedgerState.State := do
  let authed ← LedgerState.authorizeAddress ctx state spender.toStrKey
  let spent ← spendAllowance ctx authed fromAddr spender amount infiniteMax
  let debited ← updateBalances ctx spent (some fromAddr) none amount
  let dec ← decreaseTotalSupply ctx debited amount
  let events := SDK.Events.publish dec.events ctx.contractId
    [.symbol "burn".toUTF8, fromAddr.value] (encodeI128 amount)
  return { dec with events }

def allowListTransfer (ctx : LedgerState.Context) (state : LedgerState.State)
    (fromAddr toAddr : StellarAsset.Address) (amount : Int) :
    Except HostError LedgerState.State := do
  requireAllowed ctx state fromAddr
  requireAllowed ctx state toAddr
  transfer ctx state fromAddr toAddr amount

def blockListTransfer (ctx : LedgerState.Context) (state : LedgerState.State)
    (fromAddr toAddr : StellarAsset.Address) (amount : Int) :
    Except HostError LedgerState.State := do
  requireNotBlocked ctx state fromAddr
  requireNotBlocked ctx state toAddr
  transfer ctx state fromAddr toAddr amount

/-! ## Foundational Storage & Projection Bridge Lemmas -/

theorem balance_ok_eq_balOf {ctx : LedgerState.Context} {state : LedgerState.State}
    {account : StellarAsset.Address} {v : Int}
    (ok : balance ctx state account = .ok v) :
    v = balOf ctx.contractId state.store account := by
  unfold balance at ok
  obtain ⟨opt, hGet, hDone⟩ := successfulBind ok
  cases hDone
  have hGetRaw : SDK.Storage.get ctx.storage state.store .persistent balanceCodec account = .ok opt := by
    cases h : SDK.Storage.get ctx.storage state.store .persistent balanceCodec account <;>
      simp [h, Except.mapError] at hGet
    exact congrArg Except.ok hGet
  rw [SDK.Storage.get_spec] at hGetRaw
  cases hEnf : Host.Storage.enforce ctx.storage (ctx.storage.slot .persistent (balanceKey account)) .readOnly with
  | error e => simp [balanceCodec, hEnf] at hGetRaw
  | ok _ =>
    simp only [balanceCodec, hEnf] at hGetRaw
    cases hVal : Host.Storage.valueAt state.store (ctx.storage.slot .persistent (balanceKey account)) with
    | none =>
      simp [hVal] at hGetRaw; subst opt
      simp [balOf, LedgerState.Context.contractId, Host.Storage.Context.slot] at hVal ⊢
      simp [hVal]
    | some raw =>
      simp only [hVal] at hGetRaw
      cases hDec : decodeSigned128 raw with
      | error _ => simp [hDec, Except.map, Except.mapError] at hGetRaw
      | ok decoded =>
        simp [hDec, Except.map, Except.mapError] at hGetRaw
        subst opt
        simp [balOf, LedgerState.Context.contractId, Host.Storage.Context.slot] at hVal ⊢
        simp [hVal, hDec]

theorem totalSupply_ok_eq_supplyOf {ctx : LedgerState.Context} {state : LedgerState.State}
    {v : Int} (ok : totalSupply ctx state = .ok v) :
    v = supplyOf ctx.contractId state.store := by
  unfold totalSupply at ok
  obtain ⟨opt, hGet, hDone⟩ := successfulBind ok
  cases hDone
  have hGetRaw : SDK.Storage.get ctx.storage state.store .persistent totalSupplyCodec () = .ok opt := by
    cases h : SDK.Storage.get ctx.storage state.store .persistent totalSupplyCodec () <;>
      simp [h, Except.mapError] at hGet
    exact congrArg Except.ok hGet
  rw [SDK.Storage.get_spec] at hGetRaw
  cases hEnf : Host.Storage.enforce ctx.storage (ctx.storage.slot .persistent totalSupplyKey) .readOnly with
  | error e => simp [totalSupplyCodec, hEnf] at hGetRaw
  | ok _ =>
    simp only [totalSupplyCodec, hEnf] at hGetRaw
    cases hVal : Host.Storage.valueAt state.store (ctx.storage.slot .persistent totalSupplyKey) with
    | none =>
      simp [hVal] at hGetRaw; subst opt
      simp [supplyOf, LedgerState.Context.contractId, Host.Storage.Context.slot] at hVal ⊢
      simp [hVal]
    | some raw =>
      simp only [hVal] at hGetRaw
      cases hDec : decodeSigned128 raw with
      | error _ => simp [hDec, Except.map, Except.mapError] at hGetRaw
      | ok decoded =>
        simp [hDec, Except.map, Except.mapError] at hGetRaw
        subst opt
        simp [supplyOf, LedgerState.Context.contractId, Host.Storage.Context.slot] at hVal ⊢
        simp [hVal, hDec]

theorem allowanceData_ok_eq_allowanceDataOf {ctx : LedgerState.Context} {state : LedgerState.State}
    {owner spender : StellarAsset.Address} {d : AllowanceData}
    (ok : allowanceData ctx state owner spender = .ok d) :
    d = allowanceDataOf ctx.contractId ctx.time state.store owner spender := by
  unfold allowanceData at ok
  obtain ⟨opt, hGet, hDone⟩ := successfulBind ok
  cases hDone
  have hGetRaw : SDK.Storage.get ctx.storage state.store .temporary allowanceCodec
      (owner, spender) = .ok opt := by
    cases h : SDK.Storage.get ctx.storage state.store .temporary allowanceCodec (owner, spender) <;>
      simp [h, Except.mapError] at hGet
    exact congrArg Except.ok hGet
  rw [SDK.Storage.get_spec] at hGetRaw
  cases hEnf : Host.Storage.enforce ctx.storage
      (ctx.storage.slot .temporary (allowanceKey owner spender)) .readOnly with
  | error e => simp [allowanceCodec, hEnf] at hGetRaw
  | ok _ =>
    simp only [allowanceCodec, hEnf] at hGetRaw
    cases hVal : Host.Storage.valueAt state.store
        (ctx.storage.slot .temporary (allowanceKey owner spender)) with
    | none =>
      simp [hVal] at hGetRaw; subst opt
      simp [allowanceDataOf, activeAllowanceData, LedgerState.Context.contractId,
        Host.Storage.Context.slot] at hVal ⊢
      simp [hVal]
    | some raw =>
      simp only [hVal] at hGetRaw
      cases hDec : decodeAllowanceData raw with
      | error _ => simp [hDec, Except.map, Except.mapError] at hGetRaw
      | ok decoded =>
        simp [hDec, Except.map, Except.mapError] at hGetRaw
        subst opt
        simp [allowanceDataOf, LedgerState.Context.contractId, Host.Storage.Context.slot] at hVal ⊢
        simp [hVal, hDec]

theorem queryCap_ok_eq_capOf {ctx : LedgerState.Context} {state : LedgerState.State}
    {c : Int} (ok : queryCap ctx state = .ok c) :
    capOf ctx.contractId state.store = some c := by
  unfold queryCap at ok
  obtain ⟨opt, hGet, hDone⟩ := successfulBind ok
  have hGetRaw : SDK.Storage.get ctx.storage state.store .instance capCodec () = .ok opt := by
    cases h : SDK.Storage.get ctx.storage state.store .instance capCodec () <;>
      simp [h, Except.mapError] at hGet
    exact congrArg Except.ok hGet
  cases opt with
  | none => simp [throw, throwThe, MonadExceptOf.throw] at hDone
  | some cap =>
    simp [Pure.pure, Except.pure] at hDone; subst cap
    rw [SDK.Storage.get_spec] at hGetRaw
    cases hEnf : Host.Storage.enforce ctx.storage (ctx.storage.slot .instance capKey) .readOnly with
    | error e => simp [capCodec, hEnf] at hGetRaw
    | ok _ =>
      simp only [capCodec, hEnf] at hGetRaw
      cases hVal : Host.Storage.valueAt state.store (ctx.storage.slot .instance capKey) with
      | none => simp [hVal] at hGetRaw
      | some raw =>
        simp only [hVal] at hGetRaw
        cases hDec : decodeSigned128 raw with
        | error _ => simp [hDec, Except.map, Except.mapError] at hGetRaw
        | ok decoded =>
          simp [hDec, Except.map, Except.mapError] at hGetRaw
          subst decoded
          simp [capOf, LedgerState.Context.contractId, Host.Storage.Context.slot] at hVal ⊢
          simp [hVal, hDec]

theorem authorizeAddress_preserves_token_projections {ctx : LedgerState.Context}
    {state next : LedgerState.State} {addr : StrKey.Address}
    (ok : LedgerState.authorizeAddress ctx state addr = .ok next) :
    (∀ a, balOf ctx.contractId next.store a = balOf ctx.contractId state.store a) ∧
    supplyOf ctx.contractId next.store = supplyOf ctx.contractId state.store ∧
    (∀ o s, allowanceDataOf ctx.contractId ctx.time next.store o s =
      allowanceDataOf ctx.contractId ctx.time state.store o s) ∧
    capOf ctx.contractId next.store = capOf ctx.contractId state.store := by
  have hPres := LedgerState.authorizeAddress_preserves_non_nonce_slots ok
  refine ⟨fun a => balOf_congr (hPres _ fun k hEq => ?_),
    supplyOf_congr (hPres _ fun k hEq => ?_),
    fun o s => allowanceDataOf_congr (hPres _ (allowanceSlot_ne_nonceSlot ctx.storage o s)),
    capOf_congr (hPres _ fun k hEq => ?_)⟩
  · have hDur := congrArg Host.Storage.Slot.durability hEq
    simp [LedgerState.nonceSlot_durability] at hDur
  · have hDur := congrArg Host.Storage.Slot.durability hEq
    simp [LedgerState.nonceSlot_durability] at hDur
  · have hDur := congrArg Host.Storage.Slot.durability hEq
    simp [LedgerState.nonceSlot_durability] at hDur

/-! ## Core Step Effects for `setAllowance`, `spendAllowance`, `updateBalances`, and Supply -/

theorem setAllowance_effect {ctx : LedgerState.Context} {state next : LedgerState.State}
    {owner spender : StellarAsset.Address} {amount : Int} {liveUntil : UInt32}
    (ok : setAllowance ctx state owner spender amount liveUntil = .ok next) :
    0 ≤ amount ∧ FitsI128 amount ∧ liveUntil ≤ ctx.time.maxLiveUntil ∧
    (0 < amount → ctx.time.sequence ≤ liveUntil) ∧
    Host.Storage.valueAt next.store (ctx.storage.slot .temporary (allowanceKey owner spender)) =
      some (encodeAllowanceData ⟨amount, liveUntil⟩) ∧
    (∀ other, other ≠ ctx.storage.slot .temporary (allowanceKey owner spender) →
      next.store other = state.store other) := by
  unfold setAllowance at ok
  by_cases hNeg : amount < 0
  · simp [hNeg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hNeg, ↓reduceIte] at ok
    by_cases hFits : FitsI128 amount
    · simp only [hFits, ↓reduceDIte] at ok
      by_cases hBad : ctx.time.maxLiveUntil < liveUntil ||
          (0 < amount && liveUntil < ctx.time.sequence)
      · simp [hBad, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
      · simp only [hBad, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at ok
        obtain ⟨store, hSet, hDone⟩ := successfulBind ok
        cases hDone
        have hPut := Host.Storage.put_contract_data_effect _ _ _ _ _ _ (mapError_eq_ok hSet)
        dsimp [allowanceCodec] at hPut
        have hMax : liveUntil ≤ ctx.time.maxLiveUntil := by
          apply UInt32.not_lt.mp
          intro hLt
          simp [hLt] at hBad
        have hLive : 0 < amount → ctx.time.sequence ≤ liveUntil := by
          intro hPos
          apply UInt32.not_lt.mp
          intro hLt
          simp [hPos, hLt] at hBad
        exact ⟨Int.not_lt.mp hNeg, hFits, hMax, hLive, hPut.1, hPut.2.2⟩
    · simp [hFits, throw, throwThe, MonadExceptOf.throw] at ok

theorem allowanceDataOf_pos_live {contractId : Auth.ContractId} {time : Host.Storage.LedgerTime}
    {store : LedgerState.Store} {owner spender : StellarAsset.Address}
    (hPos : 0 < (allowanceDataOf contractId time store owner spender).amount) :
    ¬ (allowanceDataOf contractId time store owner spender).liveUntilLedger < time.sequence := by
  unfold allowanceDataOf activeAllowanceData at hPos ⊢
  cases hV : Host.Storage.valueAt store ⟨contractId, .temporary, allowanceKey owner spender⟩ with
  | none => simp [hV] at hPos
  | some raw =>
    simp only [hV] at hPos ⊢
    cases hD : decodeAllowanceData raw with
    | error _ => simp [hD] at hPos
    | ok d =>
      simp only [hD] at hPos ⊢
      by_cases hd : d.liveUntilLedger < time.sequence
      · simp [hd] at hPos
      · simp [hd]

theorem spendAllowance_default_effect {ctx : LedgerState.Context}
    {state next : LedgerState.State} {owner spender : StellarAsset.Address} {amount : Int}
    (ok : spendAllowance ctx state owner spender amount false = .ok next) :
    0 ≤ amount ∧
    amount ≤ allowanceOf ctx.contractId ctx.time state.store owner spender ∧
    allowanceOf ctx.contractId ctx.time next.store owner spender =
      allowanceOf ctx.contractId ctx.time state.store owner spender - amount ∧
    (∀ slot, slot ≠ ctx.storage.slot .temporary (allowanceKey owner spender) →
      next.store slot = state.store slot) := by
  unfold spendAllowance at ok
  by_cases hNeg : amount < 0
  · simp [hNeg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hNeg, ↓reduceIte, Bind.bind, Except.bind] at ok
    obtain ⟨current, hCur, ok⟩ := successfulBind ok
    have hCurEq := allowanceData_ok_eq_allowanceDataOf hCur
    by_cases hIns : current.amount < amount
    · simp [hIns, throw, throwThe, MonadExceptOf.throw] at ok
    · simp only [hIns, ↓reduceIte, Pure.pure, Except.pure,
        Bool.false_and, Bool.not_false, Bool.and_true] at ok
      by_cases hPos : 0 < amount
      · simp only [decide_eq_true hPos, ↓reduceIte] at ok
        obtain ⟨_, hFitsRem, _, _, hValAt, hOther⟩ := setAllowance_effect ok
        have hCurAmtPos : 0 < (allowanceDataOf ctx.contractId ctx.time state.store owner spender).amount := by
          rw [← hCurEq]; omega
        have hLive : ¬ current.liveUntilLedger < ctx.time.sequence := by
          rw [hCurEq]; exact allowanceDataOf_pos_live hCurAmtPos
        have hNextAllow : allowanceOf ctx.contractId ctx.time next.store owner spender =
            current.amount - amount := by
          unfold allowanceOf allowanceDataOf
          have hValAt' : Host.Storage.valueAt next.store
              ⟨ctx.contractId, .temporary, allowanceKey owner spender⟩ =
              some (encodeAllowanceData ⟨current.amount - amount, current.liveUntilLedger⟩) :=
            hValAt
          rw [hValAt']
          simp [decodeAllowanceData_encode ⟨current.amount - amount, current.liveUntilLedger⟩ hFitsRem,
            activeAllowanceData, hLive]
        have hOldAllow : allowanceOf ctx.contractId ctx.time state.store owner spender =
            current.amount := by
          unfold allowanceOf; rw [← hCurEq]
        refine ⟨Int.not_lt.mp hNeg, ?_, ?_, hOther⟩
        · rw [hOldAllow]; omega
        · rw [hNextAllow, hOldAllow]
      · simp only [decide_eq_false hPos, Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at ok
        subst next
        have hAmtZero : amount = 0 := by omega
        subst hAmtZero
        have hOldAllow : allowanceOf ctx.contractId ctx.time state.store owner spender =
            current.amount := by
          unfold allowanceOf; rw [← hCurEq]
        refine ⟨by omega, ?_, by omega, fun _ _ => rfl⟩
        rw [hOldAllow]; omega

theorem spendAllowance_infiniteMax_preserves {ctx : LedgerState.Context}
    {state next : LedgerState.State} {owner spender : StellarAsset.Address} {amount : Int}
    (hMax : allowanceOf ctx.contractId ctx.time state.store owner spender = maxI128)
    (ok : spendAllowance ctx state owner spender amount true = .ok next) :
    0 ≤ amount ∧ amount ≤ maxI128 ∧ next = state := by
  unfold spendAllowance at ok
  by_cases hNeg : amount < 0
  · simp [hNeg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hNeg, ↓reduceIte, Bind.bind, Except.bind] at ok
    obtain ⟨current, hCur, ok⟩ := successfulBind ok
    have hCurAmt : current.amount = maxI128 := by
      have hEq := congrArg AllowanceData.amount (allowanceData_ok_eq_allowanceDataOf hCur)
      exact hEq.trans hMax
    rw [hCurAmt] at ok
    by_cases hIns : maxI128 < amount
    · simp [hIns, throw, throwThe, MonadExceptOf.throw] at ok
    · simp only [hIns, ↓reduceIte, Pure.pure, Except.pure, BEq.rfl, Bool.true_and,
        Bool.not_true, Bool.and_false, Bool.false_eq_true, Except.ok.injEq] at ok
      subst next
      exact ⟨Int.not_lt.mp hNeg, by omega, rfl⟩

private theorem debitBalance_effect {ctx : LedgerState.Context}
    {state next : LedgerState.State} {fromAddr : StellarAsset.Address} {amount : Int}
    (ok : debitBalance ctx state fromAddr amount = .ok next) :
    amount ≤ balOf ctx.contractId state.store fromAddr ∧
    balOf ctx.contractId next.store fromAddr = balOf ctx.contractId state.store fromAddr - amount ∧
    (∀ other, other ≠ fromAddr →
      balOf ctx.contractId next.store other = balOf ctx.contractId state.store other) ∧
    (∀ slot, slot ≠ ctx.storage.slot .persistent (balanceKey fromAddr) →
      next.store slot = state.store slot) := by
  unfold debitBalance at ok
  obtain ⟨fromBal, hFromRead, ok⟩ := successfulBind ok
  have hFromEq := balance_ok_eq_balOf hFromRead
  by_cases hIns : fromBal < amount
  · simp [hIns, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hIns, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at ok
    by_cases hFits : FitsI128 (fromBal - amount)
    · simp only [hFits, ↓reduceDIte] at ok
      obtain ⟨debStore, hSet, hDone⟩ := successfulBind ok
      cases hDone
      have hPut := Host.Storage.put_contract_data_effect _ _ _ _ _ _ (mapError_eq_ok hSet)
      dsimp [balanceCodec] at hPut
      have hDebBal : balOf ctx.contractId debStore fromAddr = fromBal - amount := by
        unfold balOf
        change (match Host.Storage.valueAt debStore
            (ctx.storage.slot .persistent (balanceKey fromAddr)) with
          | some raw => _ | none => 0) = fromBal - amount
        rw [hPut.1]
        simp [decodeSigned128_encodeI128 _ hFits]
      refine ⟨by rw [← hFromEq]; omega, by rw [hDebBal, hFromEq], fun other hNe => ?_, hPut.2.2⟩
      apply balOf_congr
      apply hPut.2.2
      intro hEq
      exact hNe (balanceKey_injective (congrArg Host.Storage.Slot.key hEq))
    · simp [hFits, throw, throwThe, MonadExceptOf.throw] at ok

private theorem creditBalance_effect {ctx : LedgerState.Context}
    {state next : LedgerState.State} {toAddr : StellarAsset.Address} {amount : Int}
    (ok : creditBalance ctx state toAddr amount = .ok next) :
    balOf ctx.contractId next.store toAddr = balOf ctx.contractId state.store toAddr + amount ∧
    (∀ other, other ≠ toAddr →
      balOf ctx.contractId next.store other = balOf ctx.contractId state.store other) ∧
    (∀ slot, slot ≠ ctx.storage.slot .persistent (balanceKey toAddr) →
      next.store slot = state.store slot) := by
  unfold creditBalance at ok
  obtain ⟨toBal, hToRead, ok⟩ := successfulBind ok
  have hToEq := balance_ok_eq_balOf hToRead
  by_cases hFits : FitsI128 (toBal + amount)
  · simp only [hFits, ↓reduceDIte] at ok
    obtain ⟨credStore, hSet, hDone⟩ := successfulBind ok
    cases hDone
    have hPut := Host.Storage.put_contract_data_effect _ _ _ _ _ _ (mapError_eq_ok hSet)
    dsimp [balanceCodec] at hPut
    have hCredBal : balOf ctx.contractId credStore toAddr = toBal + amount := by
      unfold balOf
      change (match Host.Storage.valueAt credStore
          (ctx.storage.slot .persistent (balanceKey toAddr)) with
        | some raw => _ | none => 0) = toBal + amount
      rw [hPut.1]
      simp [decodeSigned128_encodeI128 _ hFits]
    refine ⟨by rw [hCredBal, hToEq], fun other hNe => ?_, hPut.2.2⟩
    apply balOf_congr
    apply hPut.2.2
    intro hEq
    exact hNe (balanceKey_injective (congrArg Host.Storage.Slot.key hEq))
  · simp [hFits, throw, throwThe, MonadExceptOf.throw] at ok

theorem updateBalances_transfer_effect {ctx : LedgerState.Context}
    {state next : LedgerState.State} {fromAddr toAddr : StellarAsset.Address} {amount : Int}
    (ok : updateBalances ctx state (some fromAddr) (some toAddr) amount = .ok next) :
    0 ≤ amount ∧
    amount ≤ balOf ctx.contractId state.store fromAddr ∧
    (fromAddr ≠ toAddr →
      balOf ctx.contractId next.store fromAddr = balOf ctx.contractId state.store fromAddr - amount ∧
      balOf ctx.contractId next.store toAddr = balOf ctx.contractId state.store toAddr + amount) ∧
    (fromAddr = toAddr →
      balOf ctx.contractId next.store fromAddr = balOf ctx.contractId state.store fromAddr) ∧
    (∀ other, other ≠ fromAddr → other ≠ toAddr →
      balOf ctx.contractId next.store other = balOf ctx.contractId state.store other) ∧
    (∀ slot, slot ≠ ctx.storage.slot .persistent (balanceKey fromAddr) →
      slot ≠ ctx.storage.slot .persistent (balanceKey toAddr) →
      next.store slot = state.store slot) := by
  unfold updateBalances at ok
  by_cases hNeg : amount < 0
  · simp [hNeg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hNeg, ↓reduceIte, Bind.bind, Except.bind] at ok
    obtain ⟨afterDebit, hDeb, hCred⟩ := successfulBind ok
    obtain ⟨hLe, hDebFrom, hDebOther, hDebSlots⟩ := debitBalance_effect hDeb
    obtain ⟨hCredTo, hCredOther, hCredSlots⟩ := creditBalance_effect hCred
    refine ⟨Int.not_lt.mp hNeg, hLe, ?_, ?_, ?_,
      fun slot h1 h2 => (hCredSlots slot h2).trans (hDebSlots slot h1)⟩
    · intro hNe
      exact ⟨(hCredOther fromAddr hNe).trans hDebFrom,
        hCredTo.trans (by rw [hDebOther toAddr (Ne.symm hNe)])⟩
    · intro hSame
      subst hSame
      rw [hCredTo, hDebFrom]; omega
    · intro other h1 h2
      exact (hCredOther other h2).trans (hDebOther other h1)

theorem updateBalances_credit_effect {ctx : LedgerState.Context}
    {state next : LedgerState.State} {toAddr : StellarAsset.Address} {amount : Int}
    (ok : updateBalances ctx state none (some toAddr) amount = .ok next) :
    0 ≤ amount ∧
    balOf ctx.contractId next.store toAddr = balOf ctx.contractId state.store toAddr + amount ∧
    (∀ other, other ≠ toAddr →
      balOf ctx.contractId next.store other = balOf ctx.contractId state.store other) ∧
    (∀ slot, slot ≠ ctx.storage.slot .persistent (balanceKey toAddr) →
      next.store slot = state.store slot) := by
  unfold updateBalances at ok
  by_cases hNeg : amount < 0
  · simp [hNeg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hNeg, ↓reduceIte, Bind.bind, Except.bind] at ok
    obtain ⟨hTo, hOther, hSlots⟩ := creditBalance_effect ok
    exact ⟨Int.not_lt.mp hNeg, hTo, hOther, hSlots⟩

theorem updateBalances_debit_effect {ctx : LedgerState.Context}
    {state next : LedgerState.State} {fromAddr : StellarAsset.Address} {amount : Int}
    (ok : updateBalances ctx state (some fromAddr) none amount = .ok next) :
    0 ≤ amount ∧
    amount ≤ balOf ctx.contractId state.store fromAddr ∧
    balOf ctx.contractId next.store fromAddr = balOf ctx.contractId state.store fromAddr - amount ∧
    (∀ other, other ≠ fromAddr →
      balOf ctx.contractId next.store other = balOf ctx.contractId state.store other) ∧
    (∀ slot, slot ≠ ctx.storage.slot .persistent (balanceKey fromAddr) →
      next.store slot = state.store slot) := by
  unfold updateBalances at ok
  by_cases hNeg : amount < 0
  · simp [hNeg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hNeg, ↓reduceIte, Bind.bind, Except.bind] at ok
    obtain ⟨afterDebit, hDeb, hDone⟩ := successfulBind ok
    cases hDone
    obtain ⟨hLe, hFrom, hOther, hSlots⟩ := debitBalance_effect hDeb
    exact ⟨Int.not_lt.mp hNeg, hLe, hFrom, hOther, hSlots⟩

theorem increaseTotalSupply_effect {ctx : LedgerState.Context}
    {state next : LedgerState.State} {amount : Int}
    (ok : increaseTotalSupply ctx state amount = .ok next) :
    0 ≤ amount ∧
    FitsI128 (supplyOf ctx.contractId state.store + amount) ∧
    supplyOf ctx.contractId next.store = supplyOf ctx.contractId state.store + amount ∧
    (∀ slot, slot ≠ ctx.storage.slot .persistent totalSupplyKey →
      next.store slot = state.store slot) := by
  unfold increaseTotalSupply at ok
  by_cases hNeg : amount < 0
  · simp [hNeg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hNeg, ↓reduceIte, Bind.bind, Except.bind] at ok
    obtain ⟨supply, hSup, ok⟩ := successfulBind ok
    have hSupEq := totalSupply_ok_eq_supplyOf hSup
    by_cases hFits : FitsI128 (supply + amount)
    · simp only [hFits, ↓reduceDIte] at ok
      obtain ⟨store, hSet, hDone⟩ := successfulBind ok
      cases hDone
      have hPut := Host.Storage.put_contract_data_effect _ _ _ _ _ _ (mapError_eq_ok hSet)
      dsimp [totalSupplyCodec] at hPut
      have hNextSup : supplyOf ctx.contractId store = supply + amount := by
        unfold supplyOf
        change (match Host.Storage.valueAt store (ctx.storage.slot .persistent totalSupplyKey) with
          | some raw => _ | none => 0) = supply + amount
        rw [hPut.1]
        simp [decodeSigned128_encodeI128 _ hFits]
      exact ⟨Int.not_lt.mp hNeg, hSupEq ▸ hFits, by rw [hNextSup, hSupEq], hPut.2.2⟩
    · simp [hFits, throw, throwThe, MonadExceptOf.throw] at ok

theorem decreaseTotalSupply_effect {ctx : LedgerState.Context}
    {state next : LedgerState.State} {amount : Int}
    (ok : decreaseTotalSupply ctx state amount = .ok next) :
    0 ≤ amount ∧
    amount ≤ supplyOf ctx.contractId state.store ∧
    supplyOf ctx.contractId next.store = supplyOf ctx.contractId state.store - amount ∧
    (∀ slot, slot ≠ ctx.storage.slot .persistent totalSupplyKey →
      next.store slot = state.store slot) := by
  unfold decreaseTotalSupply at ok
  by_cases hNeg : amount < 0
  · simp [hNeg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hNeg, ↓reduceIte, Bind.bind, Except.bind] at ok
    obtain ⟨supply, hSup, ok⟩ := successfulBind ok
    have hSupEq := totalSupply_ok_eq_supplyOf hSup
    by_cases hIns : supply < amount
    · simp [hIns, throw, throwThe, MonadExceptOf.throw] at ok
    · simp only [hIns, ↓reduceIte] at ok
      by_cases hFits : FitsI128 (supply - amount)
      · simp only [hFits, ↓reduceDIte] at ok
        obtain ⟨store, hSet, hDone⟩ := successfulBind ok
        cases hDone
        have hPut := Host.Storage.put_contract_data_effect _ _ _ _ _ _ (mapError_eq_ok hSet)
        dsimp [totalSupplyCodec] at hPut
        have hNextSup : supplyOf ctx.contractId store = supply - amount := by
          unfold supplyOf
          change (match Host.Storage.valueAt store (ctx.storage.slot .persistent totalSupplyKey) with
            | some raw => _ | none => 0) = supply - amount
          rw [hPut.1]
          simp [decodeSigned128_encodeI128 _ hFits]
        exact ⟨Int.not_lt.mp hNeg, by rw [← hSupEq]; omega, by rw [hNextSup, hSupEq], hPut.2.2⟩
      · simp [hFits, throw, throwThe, MonadExceptOf.throw] at ok

/-! ## Flagship Security & Conservation Theorems -/

/-- 1. `negative_amount_rejected`: all of `approve`, `transfer`, `transferFrom`, `mint`, and `burn`
fail without mutating state when `amount < 0` (`runAtomic` rolls back completely to `state`). -/
theorem negative_amount_rejected (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner spender fromAddr toAddr : StellarAsset.Address) (amount : Int)
    (liveUntil : UInt32) (neg : amount < 0) :
    (∃ err, LedgerState.runAtomic
      (fun s a => (approve ctx s owner spender a liveUntil).map ((), ·)) state amount =
        (.error err, state)) ∧
    (∃ err, LedgerState.runAtomic
      (fun s a => (transfer ctx s fromAddr toAddr a).map ((), ·)) state amount =
        (.error err, state)) ∧
    (∃ err, LedgerState.runAtomic
      (fun s a => (transferFrom ctx s spender fromAddr toAddr a).map ((), ·)) state amount =
        (.error err, state)) ∧
    LedgerState.runAtomic
      (fun s a => (mint ctx s toAddr a).map ((), ·)) state amount =
        (.error lessThanZero, state) ∧
    (∃ err, LedgerState.runAtomic
      (fun s a => (burn ctx s fromAddr a).map ((), ·)) state amount =
        (.error err, state)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · cases hAuth : LedgerState.authorizeAddress ctx state owner.toStrKey with
    | error e =>
      exact ⟨e, LedgerState.runAtomic_error (by simp [approve, hAuth, Bind.bind, Except.bind, Except.map])⟩
    | ok authed =>
      exact ⟨lessThanZero, LedgerState.runAtomic_error
        (by simp [approve, hAuth, setAllowance, neg, Bind.bind, Except.bind, Except.map,
          throw, throwThe, MonadExceptOf.throw])⟩
  · cases hAuth : LedgerState.authorizeAddress ctx state fromAddr.toStrKey with
    | error e =>
      exact ⟨e, LedgerState.runAtomic_error (by simp [transfer, hAuth, Bind.bind, Except.bind, Except.map])⟩
    | ok authed =>
      exact ⟨lessThanZero, LedgerState.runAtomic_error
        (by simp [transfer, hAuth, updateBalances, neg, Bind.bind, Except.bind, Except.map,
          throw, throwThe, MonadExceptOf.throw])⟩
  · cases hAuth : LedgerState.authorizeAddress ctx state spender.toStrKey with
    | error e =>
      exact ⟨e, LedgerState.runAtomic_error
        (by simp [transferFrom, hAuth, Bind.bind, Except.bind, Except.map])⟩
    | ok authed =>
      exact ⟨lessThanZero, LedgerState.runAtomic_error
        (by simp [transferFrom, hAuth, spendAllowance, neg, Bind.bind, Except.bind, Except.map,
          throw, throwThe, MonadExceptOf.throw])⟩
  · exact LedgerState.runAtomic_error
      (by simp [mint, increaseTotalSupply, neg, Bind.bind, Except.bind, Except.map,
        throw, throwThe, MonadExceptOf.throw])
  · cases hAuth : LedgerState.authorizeAddress ctx state fromAddr.toStrKey with
    | error e =>
      exact ⟨e, LedgerState.runAtomic_error (by simp [burn, hAuth, Bind.bind, Except.bind, Except.map])⟩
    | ok authed =>
      exact ⟨lessThanZero, LedgerState.runAtomic_error
        (by simp [burn, hAuth, updateBalances, neg, Bind.bind, Except.bind, Except.map,
          throw, throwThe, MonadExceptOf.throw])⟩

/-- 2. `expired_allowance_zero_and_blocks_positive_spend`: when an allowance entry is expired
(`liveUntilLedger < ctx.time.sequence`), `allowance` returns `0` and any positive
`spendAllowance`, `transferFrom`, or `burnFrom` is rejected! -/
theorem expired_allowance_zero_and_blocks_positive_spend
    (ctx : LedgerState.Context) (state : LedgerState.State)
    (owner spender toAddr : StellarAsset.Address) (entry : AllowanceData) (amount : Int)
    (stored : SDK.Storage.get ctx.storage state.store .temporary allowanceCodec (owner, spender) =
      .ok (some entry))
    (expired : entry.liveUntilLedger < ctx.time.sequence)
    (pos : 0 < amount) :
    allowance ctx state owner spender = .ok 0 ∧
    spendAllowance ctx state owner spender amount = .error insufficientAllowance ∧
    (∃ err, LedgerState.runAtomic
      (fun s a => (transferFrom ctx s spender owner toAddr a).map ((), ·)) state amount =
        (.error err, state)) ∧
    (∃ err, LedgerState.runAtomic
      (fun s a => (burnFrom ctx s spender owner a).map ((), ·)) state amount =
        (.error err, state)) := by
  have hAllowData : allowanceData ctx state owner spender = .ok ⟨0, 0⟩ := by
    simp [allowanceData, stored, activeAllowanceData, expired, Except.mapError,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hNotNeg : ¬ amount < 0 := by omega
  refine ⟨by simp [allowance, hAllowData, Except.map], ?_, ?_, ?_⟩
  · simp [spendAllowance, hNotNeg, hAllowData, pos, Bind.bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw]
  · cases hAuth : LedgerState.authorizeAddress ctx state spender.toStrKey with
    | error e =>
      exact ⟨e, LedgerState.runAtomic_error
        (by simp [transferFrom, hAuth, Bind.bind, Except.bind, Except.map])⟩
    | ok authed =>
      have hSlotEq := LedgerState.authorizeAddress_preserves_non_nonce_slots hAuth
        (ctx.storage.slot .temporary (allowanceKey owner spender))
        (allowanceSlot_ne_nonceSlot ctx.storage owner spender)
      have hStoredAuth :
          SDK.Storage.get ctx.storage authed.store .temporary allowanceCodec (owner, spender) =
            .ok (some entry) := by
        rw [SDK.Storage.get_spec] at stored ⊢
        simpa [allowanceCodec, Host.Storage.valueAt, hSlotEq] using stored
      have hAllowAuth : allowanceData ctx authed owner spender = .ok ⟨0, 0⟩ := by
        simp [allowanceData, hStoredAuth, activeAllowanceData, expired, Except.mapError,
          Bind.bind, Except.bind, Pure.pure, Except.pure]
      exact ⟨insufficientAllowance, LedgerState.runAtomic_error
        (by simp [transferFrom, hAuth, spendAllowance, hNotNeg, hAllowAuth, pos,
          Bind.bind, Except.bind, Except.map, throw, throwThe, MonadExceptOf.throw])⟩
  · cases hAuth : LedgerState.authorizeAddress ctx state spender.toStrKey with
    | error e =>
      exact ⟨e, LedgerState.runAtomic_error
        (by simp [burnFrom, hAuth, Bind.bind, Except.bind, Except.map])⟩
    | ok authed =>
      have hSlotEq := LedgerState.authorizeAddress_preserves_non_nonce_slots hAuth
        (ctx.storage.slot .temporary (allowanceKey owner spender))
        (allowanceSlot_ne_nonceSlot ctx.storage owner spender)
      have hStoredAuth :
          SDK.Storage.get ctx.storage authed.store .temporary allowanceCodec (owner, spender) =
            .ok (some entry) := by
        rw [SDK.Storage.get_spec] at stored ⊢
        simpa [allowanceCodec, Host.Storage.valueAt, hSlotEq] using stored
      have hAllowAuth : allowanceData ctx authed owner spender = .ok ⟨0, 0⟩ := by
        simp [allowanceData, hStoredAuth, activeAllowanceData, expired, Except.mapError,
          Bind.bind, Except.bind, Pure.pure, Except.pure]
      exact ⟨insufficientAllowance, LedgerState.runAtomic_error
        (by simp [burnFrom, hAuth, spendAllowance, hNotNeg, hAllowAuth, pos,
          Bind.bind, Except.bind, Except.map, throw, throwThe, MonadExceptOf.throw])⟩

/-- 3a. `transfer_unauthorized_rollback`: unauthorized `from` fails and rolls back atomically. -/
theorem transfer_unauthorized_rollback (ctx : LedgerState.Context) (state : LedgerState.State)
    (fromId : SourceAccountAuth.Account) (toAddr : StellarAsset.Address) (amount : Int)
    (noSigned : state.signedAuthorization = none)
    (nonempty : state.auth.frames ≠ [])
    (wrong : fromId ≠ state.auth.source) :
    LedgerState.runAtomic
      (fun s a => (transfer ctx s (.account fromId) toAddr a).map ((), ·)) state amount =
        (.error (.hostError 9 6), state) := by
  apply LedgerState.runAtomic_error
  have hAuth := LedgerState.authorizeAddress_source_wrong_account ctx state fromId .current
    noSigned nonempty wrong
  simp [transfer, StellarAsset.Address.toStrKey, hAuth, Bind.bind, Except.bind, Except.map]

/-- 3b. `transfer_insufficient_balance_rollback`: transferring more than `from`'s balance fails
with `insufficientBalance` and rolls back all state atomically. -/
theorem transfer_insufficient_balance_rollback (ctx : LedgerState.Context)
    (state authed : LedgerState.State) (fromAddr toAddr : StellarAsset.Address)
    (amount fromBal : Int) (nonneg : 0 ≤ amount)
    (hAuth : LedgerState.authorizeAddress ctx state fromAddr.toStrKey = .ok authed)
    (hBal : balance ctx authed fromAddr = .ok fromBal)
    (insufficient : fromBal < amount) :
    LedgerState.runAtomic
      (fun s a => (transfer ctx s fromAddr toAddr a).map ((), ·)) state amount =
        (.error insufficientBalance, state) := by
  apply LedgerState.runAtomic_error
  have hNotNeg : ¬ amount < 0 := Int.not_lt.mpr nonneg
  simp [transfer, hAuth, updateBalances, debitBalance, hNotNeg, hBal, insufficient,
    Bind.bind, Except.bind, Except.map, throw, throwThe, MonadExceptOf.throw]

/-- 4. `transfer_conserves_pair_and_totalSupply`: handles both distinct (`fromAddr ≠ toAddr`) and
self-transfer (`fromAddr = toAddr`), preserves all third-party balances, and preserves
`totalSupply`. -/
theorem transfer_conserves_pair_and_totalSupply {ctx : LedgerState.Context}
    {state next : LedgerState.State} {fromAddr toAddr : StellarAsset.Address}
    {amount : Int} {muxedId : Option (BitVec 64)}
    (ok : transfer ctx state fromAddr toAddr amount muxedId = .ok next) :
    0 ≤ amount ∧
    amount ≤ balOf ctx.contractId state.store fromAddr ∧
    (fromAddr ≠ toAddr →
      balOf ctx.contractId next.store fromAddr = balOf ctx.contractId state.store fromAddr - amount ∧
      balOf ctx.contractId next.store toAddr = balOf ctx.contractId state.store toAddr + amount ∧
      balOf ctx.contractId next.store fromAddr + balOf ctx.contractId next.store toAddr =
        balOf ctx.contractId state.store fromAddr + balOf ctx.contractId state.store toAddr) ∧
    (fromAddr = toAddr →
      balOf ctx.contractId next.store fromAddr = balOf ctx.contractId state.store fromAddr) ∧
    (∀ other, other ≠ fromAddr → other ≠ toAddr →
      balOf ctx.contractId next.store other = balOf ctx.contractId state.store other) ∧
    supplyOf ctx.contractId next.store = supplyOf ctx.contractId state.store := by
  unfold transfer at ok
  obtain ⟨authed, hAuth, ok⟩ := successfulBind ok
  obtain ⟨updated, hUpd, hDone⟩ := successfulBind ok
  cases hDone
  dsimp only
  obtain ⟨hAuthBal, hAuthSup, _, _⟩ := authorizeAddress_preserves_token_projections hAuth
  obtain ⟨hNonneg, hLe, hDiff, hSame, hOther, hSlots⟩ := updateBalances_transfer_effect hUpd
  have hSupPres : supplyOf ctx.contractId updated.store = supplyOf ctx.contractId authed.store := by
    apply supplyOf_congr
    apply hSlots
    · intro hEq; exact balanceKey_ne_totalSupplyKey fromAddr (congrArg Host.Storage.Slot.key hEq).symm
    · intro hEq; exact balanceKey_ne_totalSupplyKey toAddr (congrArg Host.Storage.Slot.key hEq).symm
  refine ⟨hNonneg, by simpa [hAuthBal fromAddr] using hLe, ?_, ?_, ?_,
    hSupPres.trans hAuthSup⟩
  · intro hNe
    obtain ⟨hF, hT⟩ := hDiff hNe
    rw [hAuthBal fromAddr] at hF
    rw [hAuthBal toAddr] at hT
    exact ⟨hF, hT, by omega⟩
  · intro hEq
    simpa [hAuthBal fromAddr] using hSame hEq
  · intro other h1 h2
    exact (hOther other h1 h2).trans (hAuthBal other)

/-- 5. `transferFrom_deducts_allowance_and_conserves_supply`: `transferFrom` deducts exact
`amount` from `(fromAddr, spender)` allowance, conserves balances for both `fromAddr ≠ toAddr`
and `fromAddr = toAddr`, and preserves `totalSupply`. -/
theorem transferFrom_deducts_allowance_and_conserves_supply {ctx : LedgerState.Context}
    {state next : LedgerState.State} {spender fromAddr toAddr : StellarAsset.Address} {amount : Int}
    (ok : transferFrom ctx state spender fromAddr toAddr amount false = .ok next) :
    0 ≤ amount ∧
    amount ≤ allowanceOf ctx.contractId ctx.time state.store fromAddr spender ∧
    allowanceOf ctx.contractId ctx.time next.store fromAddr spender =
      allowanceOf ctx.contractId ctx.time state.store fromAddr spender - amount ∧
    (fromAddr ≠ toAddr →
      balOf ctx.contractId next.store fromAddr = balOf ctx.contractId state.store fromAddr - amount ∧
      balOf ctx.contractId next.store toAddr = balOf ctx.contractId state.store toAddr + amount ∧
      balOf ctx.contractId next.store fromAddr + balOf ctx.contractId next.store toAddr =
        balOf ctx.contractId state.store fromAddr + balOf ctx.contractId state.store toAddr) ∧
    (fromAddr = toAddr →
      balOf ctx.contractId next.store fromAddr = balOf ctx.contractId state.store fromAddr) ∧
    (∀ other, other ≠ fromAddr → other ≠ toAddr →
      balOf ctx.contractId next.store other = balOf ctx.contractId state.store other) ∧
    supplyOf ctx.contractId next.store = supplyOf ctx.contractId state.store := by
  unfold transferFrom at ok
  obtain ⟨authed, hAuth, ok⟩ := successfulBind ok
  obtain ⟨spent, hSpend, ok⟩ := successfulBind ok
  obtain ⟨updated, hUpd, hDone⟩ := successfulBind ok
  cases hDone
  dsimp only
  obtain ⟨hAuthBal, hAuthSup, hAuthAllowD, _⟩ := authorizeAddress_preserves_token_projections hAuth
  have hAuthAllow : allowanceOf ctx.contractId ctx.time authed.store fromAddr spender =
      allowanceOf ctx.contractId ctx.time state.store fromAddr spender := by
    simp [allowanceOf, hAuthAllowD]
  obtain ⟨hNonneg, hAllowLe, hAllowNext, hSpendSlots⟩ := spendAllowance_default_effect hSpend
  have hSpendBal : ∀ a, balOf ctx.contractId spent.store a = balOf ctx.contractId state.store a := by
    intro a
    refine (balOf_congr (hSpendSlots _ ?_)).trans (hAuthBal a)
    intro hEq
    have hDur := congrArg Host.Storage.Slot.durability hEq
    simp [Host.Storage.Context.slot] at hDur
  have hSpendSup : supplyOf ctx.contractId spent.store = supplyOf ctx.contractId state.store := by
    refine (supplyOf_congr (hSpendSlots _ ?_)).trans hAuthSup
    intro hEq
    have hDur := congrArg Host.Storage.Slot.durability hEq
    simp [Host.Storage.Context.slot] at hDur
  obtain ⟨_, _, hDiff, hSame, hOther, hUpdSlots⟩ := updateBalances_transfer_effect hUpd
  have hUpdAllow : allowanceOf ctx.contractId ctx.time updated.store fromAddr spender =
      allowanceOf ctx.contractId ctx.time spent.store fromAddr spender := by
    apply allowanceOf_congr
    apply hUpdSlots
    · intro hEq; have hDur := congrArg Host.Storage.Slot.durability hEq
      simp [Host.Storage.Context.slot] at hDur
    · intro hEq; have hDur := congrArg Host.Storage.Slot.durability hEq
      simp [Host.Storage.Context.slot] at hDur
  have hUpdSup : supplyOf ctx.contractId updated.store = supplyOf ctx.contractId spent.store := by
    apply supplyOf_congr
    apply hUpdSlots
    · intro hEq; exact balanceKey_ne_totalSupplyKey fromAddr (congrArg Host.Storage.Slot.key hEq).symm
    · intro hEq; exact balanceKey_ne_totalSupplyKey toAddr (congrArg Host.Storage.Slot.key hEq).symm
  refine ⟨hNonneg, by simpa [hAuthAllow] using hAllowLe,
    by rw [hUpdAllow, hAllowNext, hAuthAllow], ?_, ?_, ?_, hUpdSup.trans hSpendSup⟩
  · intro hNe
    obtain ⟨hF, hT⟩ := hDiff hNe
    rw [hSpendBal fromAddr] at hF
    rw [hSpendBal toAddr] at hT
    exact ⟨hF, hT, by omega⟩
  · intro hEq
    simpa [hSpendBal fromAddr] using hSame hEq
  · intro other h1 h2
    exact (hOther other h1 h2).trans (hSpendBal other)

/-- 6a. `mint_increases_balance_and_totalSupply_exact`: `mint` increases `toAddr`'s balance and
`totalSupply` by exact `amount` and preserves all other balances. -/
theorem mint_increases_balance_and_totalSupply_exact {ctx : LedgerState.Context}
    {state next : LedgerState.State} {toAddr : StellarAsset.Address} {amount : Int}
    (ok : mint ctx state toAddr amount = .ok next) :
    0 ≤ amount ∧
    balOf ctx.contractId next.store toAddr = balOf ctx.contractId state.store toAddr + amount ∧
    (∀ other, other ≠ toAddr →
      balOf ctx.contractId next.store other = balOf ctx.contractId state.store other) ∧
    supplyOf ctx.contractId next.store = supplyOf ctx.contractId state.store + amount := by
  unfold mint at ok
  obtain ⟨inc, hInc, ok⟩ := successfulBind ok
  obtain ⟨updated, hUpd, hDone⟩ := successfulBind ok
  cases hDone
  obtain ⟨hNonneg, _, hIncSup, hIncSlots⟩ := increaseTotalSupply_effect hInc
  have hIncBal : ∀ a, balOf ctx.contractId inc.store a = balOf ctx.contractId state.store a := by
    intro a
    apply balOf_congr
    apply hIncSlots
    intro hEq
    exact balanceKey_ne_totalSupplyKey a (congrArg Host.Storage.Slot.key hEq)
  obtain ⟨_, hToBal, hOtherBal, hUpdSlots⟩ := updateBalances_credit_effect hUpd
  have hUpdSup : supplyOf ctx.contractId updated.store = supplyOf ctx.contractId inc.store := by
    apply supplyOf_congr
    apply hUpdSlots
    intro hEq
    exact balanceKey_ne_totalSupplyKey toAddr (congrArg Host.Storage.Slot.key hEq).symm
  exact ⟨hNonneg, by rw [hToBal, hIncBal toAddr],
    fun other hNe => (hOtherBal other hNe).trans (hIncBal other),
    by rw [hUpdSup, hIncSup]⟩

/-- 6b. `burn_decreases_balance_and_totalSupply_exact`: `burn` decreases `fromAddr`'s balance and
`totalSupply` by exact `amount` and preserves all other balances. -/
theorem burn_decreases_balance_and_totalSupply_exact {ctx : LedgerState.Context}
    {state next : LedgerState.State} {fromAddr : StellarAsset.Address} {amount : Int}
    (ok : burn ctx state fromAddr amount = .ok next) :
    0 ≤ amount ∧
    amount ≤ balOf ctx.contractId state.store fromAddr ∧
    amount ≤ supplyOf ctx.contractId state.store ∧
    balOf ctx.contractId next.store fromAddr = balOf ctx.contractId state.store fromAddr - amount ∧
    (∀ other, other ≠ fromAddr →
      balOf ctx.contractId next.store other = balOf ctx.contractId state.store other) ∧
    supplyOf ctx.contractId next.store = supplyOf ctx.contractId state.store - amount := by
  unfold burn at ok
  obtain ⟨authed, hAuth, ok⟩ := successfulBind ok
  obtain ⟨debited, hDeb, ok⟩ := successfulBind ok
  obtain ⟨dec, hDec, hDone⟩ := successfulBind ok
  cases hDone
  obtain ⟨hAuthBal, hAuthSup, _, _⟩ := authorizeAddress_preserves_token_projections hAuth
  obtain ⟨hNonneg, hBalLe, hFromNext, hOtherBal, hDebSlots⟩ := updateBalances_debit_effect hDeb
  have hDebSup : supplyOf ctx.contractId debited.store = supplyOf ctx.contractId state.store := by
    refine (supplyOf_congr (hDebSlots _ ?_)).trans hAuthSup
    intro hEq
    exact balanceKey_ne_totalSupplyKey fromAddr (congrArg Host.Storage.Slot.key hEq).symm
  obtain ⟨_, hSupLe, hDecSup, hDecSlots⟩ := decreaseTotalSupply_effect hDec
  have hDecBal : ∀ a, balOf ctx.contractId dec.store a = balOf ctx.contractId debited.store a := by
    intro a
    apply balOf_congr
    apply hDecSlots
    intro hEq
    exact balanceKey_ne_totalSupplyKey a (congrArg Host.Storage.Slot.key hEq)
  exact ⟨hNonneg, by simpa [hAuthBal fromAddr] using hBalLe,
    by simpa [hDebSup] using hSupLe,
    by rw [hDecBal fromAddr, hFromNext, hAuthBal fromAddr],
    fun other hNe => (hDecBal other).trans ((hOtherBal other hNe).trans (hAuthBal other)),
    by rw [hDecSup, hDebSup]⟩

/-- 6c. `cappedMint_preserves_supply_le_cap`: any successful `cappedMint` keeps the new
`totalSupply` bounded by the configured `.instance` `Cap`. -/
theorem cappedMint_preserves_supply_le_cap {ctx : LedgerState.Context}
    {state next : LedgerState.State} {toAddr : StellarAsset.Address} {amount : Int}
    (ok : cappedMint ctx state toAddr amount = .ok next) :
    ∃ cap,
      capOf ctx.contractId state.store = some cap ∧
      capOf ctx.contractId next.store = some cap ∧
      0 ≤ amount ∧
      supplyOf ctx.contractId next.store = supplyOf ctx.contractId state.store + amount ∧
      supplyOf ctx.contractId next.store ≤ cap := by
  unfold cappedMint at ok
  obtain ⟨supply, hSup, ok⟩ := successfulBind ok
  obtain ⟨⟨⟩, hChk, hMint⟩ := successfulBind ok
  have hSupEq := totalSupply_ok_eq_supplyOf hSup
  unfold checkCap at hChk
  obtain ⟨cap, hCap, hChk⟩ := successfulBind hChk
  have hCapEq := queryCap_ok_eq_capOf hCap
  by_cases hFits : FitsI128 (supply + amount)
  · simp only [hFits, ↓reduceDIte] at hChk
    by_cases hEx : cap < supply + amount
    · simp [hEx, throw, throwThe, MonadExceptOf.throw] at hChk
    · obtain ⟨hNonneg, _, _, hMintSup⟩ := mint_increases_balance_and_totalSupply_exact hMint
      unfold mint at hMint
      obtain ⟨inc, hInc, hMint⟩ := successfulBind hMint
      obtain ⟨updated, hUpd, hDone⟩ := successfulBind hMint
      cases hDone
      obtain ⟨_, _, _, hIncSlots⟩ := increaseTotalSupply_effect hInc
      obtain ⟨_, _, _, hUpdSlots⟩ := updateBalances_credit_effect hUpd
      have hCapNext : capOf ctx.contractId updated.store = some cap := by
        have h1 : capOf ctx.contractId updated.store = capOf ctx.contractId inc.store :=
          capOf_congr (hUpdSlots _ (by intro h; cases congrArg Host.Storage.Slot.durability h))
        have h2 : capOf ctx.contractId inc.store = capOf ctx.contractId state.store :=
          capOf_congr (hIncSlots _ (by intro h; cases congrArg Host.Storage.Slot.durability h))
        exact h1.trans (h2.trans hCapEq)
      exact ⟨cap, hCapEq, hCapNext, hNonneg, hMintSup,
        by rw [hMintSup, ← hSupEq]; omega⟩
  · simp [hFits, throw, throwThe, MonadExceptOf.throw] at hChk

/-! ## Concrete Non-Vacuity Witness -/

private def witnessTokenContract : Auth.ContractId := 10#256
private def witnessAliceId : BitVec 256 := 1#256
private def witnessBobId : BitVec 256 := 2#256
private def witnessAlice : StellarAsset.Address := .account witnessAliceId
private def witnessBob : StellarAsset.Address := .account witnessBobId

private def witnessCtx : LedgerState.Context :=
  { storage := ⟨witnessTokenContract, fun _ => some .readWrite, 100, 100⟩
    time := { sequence := 100, maxLiveUntil := 10000 }
    source := witnessAliceId }

private def witnessInv : Auth.Invocation RuntimeVal := ⟨witnessTokenContract, "tx", []⟩
private def witnessGrant : Auth.Tree RuntimeVal := .node witnessInv []

private def witnessInitState : LedgerState.State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start witnessAliceId witnessInv
      [witnessGrant, witnessGrant, witnessGrant]
    contractTtl := fun _ => none
    events := #[] }

private def witnessFlow : Except HostError (Int × Int × Int × Int) := do
  let s1 ← setCap witnessCtx witnessInitState 1000
  let s2 ← cappedMint witnessCtx s1 witnessAlice 600
  let s3 ← approve witnessCtx s2 witnessAlice witnessBob 250 500
  -- Switch transaction source to Bob for `transferFrom`, then back to Alice for `burn`
  let s3Bob := { s3 with auth := SourceAccountAuth.State.start witnessBobId witnessInv [witnessGrant] }
  let s4 ← transferFrom witnessCtx s3Bob witnessBob witnessAlice witnessBob 150
  let s4Alice := { s4 with auth := SourceAccountAuth.State.start witnessAliceId witnessInv [witnessGrant] }
  let s5 ← burn witnessCtx s4Alice witnessAlice 50
  let aliceBal ← balance witnessCtx s5 witnessAlice
  let bobBal ← balance witnessCtx s5 witnessBob
  let remAllow ← allowance witnessCtx s5 witnessAlice witnessBob
  let sup ← totalSupply witnessCtx s5
  return (aliceBal, bobBal, remAllow, sup)

/-- End-to-end concrete non-vacuity witness exercising `setCap`, `cappedMint`, `approve`,
`transferFrom`, and `burn` over real `LedgerState`, verifying concrete balances, remaining
allowance, and `totalSupply`. -/
theorem fungibleToken_end_to_end_witness :
    ∃ s1 s2 s3 s4 s5,
      setCap witnessCtx witnessInitState 1000 = .ok s1 ∧
      cappedMint witnessCtx s1 witnessAlice 600 = .ok s2 ∧
      approve witnessCtx s2 witnessAlice witnessBob 250 500 = .ok s3 ∧
      transferFrom witnessCtx
        { s3 with auth := SourceAccountAuth.State.start witnessBobId witnessInv [witnessGrant] }
        witnessBob witnessAlice witnessBob 150 = .ok s4 ∧
      burn witnessCtx
        { s4 with auth := SourceAccountAuth.State.start witnessAliceId witnessInv [witnessGrant] }
        witnessAlice 50 = .ok s5 ∧
      balOf witnessCtx.contractId s5.store witnessAlice = 400 ∧
      balOf witnessCtx.contractId s5.store witnessBob = 150 ∧
      allowanceOf witnessCtx.contractId witnessCtx.time s5.store witnessAlice witnessBob = 100 ∧
      supplyOf witnessCtx.contractId s5.store = 550 := by
  have f1000 : FitsI128 1000 := by decide
  have f600 : FitsI128 600 := by decide
  have f450 : FitsI128 450 := by decide
  have f400 : FitsI128 400 := by decide
  have f550 : FitsI128 550 := by decide
  have f250 : FitsI128 250 := by decide
  have f150 : FitsI128 150 := by decide
  have f100 : FitsI128 100 := by decide
  have f50 : FitsI128 50 := by decide
  have hTtlPers : witnessCtx.storage.ttlForNewEntry .persistent = some 100 := rfl
  have hTtlTemp : witnessCtx.storage.ttlForNewEntry .temporary = some 100 := rfl
  have hTtlInst : witnessCtx.storage.ttlForNewEntry .instance = none := rfl
  have hTimeSeq : witnessCtx.time.sequence = 100 := rfl
  have hTimeMax : witnessCtx.time.maxLiveUntil = 10000 := rfl
  have hSlotEq : ∀ dur k,
      (⟨witnessCtx.contractId, dur, k⟩ : Host.Storage.Slot Auth.ContractId RuntimeVal) =
        witnessCtx.storage.slot dur k := fun _ _ => rfl
  have hEnf : ∀ slot, Host.Storage.enforce witnessCtx.storage slot .readOnly = .ok () ∧
      Host.Storage.enforce witnessCtx.storage slot .readWrite = .ok () := by
    intro slot; simp [witnessCtx, Host.Storage.enforce, Host.Storage.Access.permits]
  have hNeCapSup : witnessCtx.storage.slot .persistent totalSupplyKey ≠
      witnessCtx.storage.slot .instance capKey := by
    intro h; cases congrArg Host.Storage.Slot.durability h
  have hNeCapAlice : witnessCtx.storage.slot .persistent (balanceKey witnessAlice) ≠
      witnessCtx.storage.slot .instance capKey := by
    intro h; cases congrArg Host.Storage.Slot.durability h
  have hNeCapBob : witnessCtx.storage.slot .persistent (balanceKey witnessBob) ≠
      witnessCtx.storage.slot .instance capKey := by
    intro h; cases congrArg Host.Storage.Slot.durability h
  have hNeSupAlice : witnessCtx.storage.slot .persistent (balanceKey witnessAlice) ≠
      witnessCtx.storage.slot .persistent totalSupplyKey := by
    intro h; exact balanceKey_ne_totalSupplyKey witnessAlice (congrArg Host.Storage.Slot.key h)
  have hNeSupBob : witnessCtx.storage.slot .persistent (balanceKey witnessBob) ≠
      witnessCtx.storage.slot .persistent totalSupplyKey := by
    intro h; exact balanceKey_ne_totalSupplyKey witnessBob (congrArg Host.Storage.Slot.key h)
  have hNeAliceBob : witnessCtx.storage.slot .persistent (balanceKey witnessBob) ≠
      witnessCtx.storage.slot .persistent (balanceKey witnessAlice) := by
    intro h
    have hEq := balanceKey_injective (congrArg Host.Storage.Slot.key h)
    simp [witnessAlice, witnessBob, witnessAliceId, witnessBobId] at hEq
  have hNeAllow : ∀ dur k, dur ≠ .temporary →
      witnessCtx.storage.slot dur k ≠
        witnessCtx.storage.slot .temporary (allowanceKey witnessAlice witnessBob) := by
    intro dur k h hEq; exact h (congrArg Host.Storage.Slot.durability hEq)
  have hPersAllow : ∀ k,
      witnessCtx.storage.slot .persistent k ≠
        witnessCtx.storage.slot .temporary (allowanceKey witnessAlice witnessBob) :=
    fun k => hNeAllow .persistent k (by decide)
  have hInstAllow : ∀ k,
      witnessCtx.storage.slot .instance k ≠
        witnessCtx.storage.slot .temporary (allowanceKey witnessAlice witnessBob) :=
    fun k => hNeAllow .instance k (by decide)
  have hAInit : SourceAccountAuth.authorize
      (SourceAccountAuth.State.start witnessAliceId witnessInv
        [witnessGrant, witnessGrant, witnessGrant]) witnessAliceId .current =
      .ok ⟨witnessAliceId, [witnessInv],
        [⟨witnessGrant, [[]], [⟨witnessInv, some []⟩]⟩,
         ⟨witnessGrant, [], [⟨witnessInv, none⟩]⟩,
         ⟨witnessGrant, [], [⟨witnessInv, none⟩]⟩], []⟩ := rfl
  have hASingleAlice : SourceAccountAuth.authorize
      (SourceAccountAuth.State.start witnessAliceId witnessInv [witnessGrant])
      witnessAliceId .current =
      .ok ⟨witnessAliceId, [witnessInv],
        [⟨witnessGrant, [[]], [⟨witnessInv, some []⟩]⟩], []⟩ := rfl
  have hASingleBob : SourceAccountAuth.authorize
      (SourceAccountAuth.State.start witnessBobId witnessInv [witnessGrant])
      witnessBobId .current =
      .ok ⟨witnessBobId, [witnessInv],
        [⟨witnessGrant, [[]], [⟨witnessInv, some []⟩]⟩], []⟩ := rfl
  have hAuthAlice : ∀ (st : LedgerState.State) a',
      st.signedAuthorization = none →
      SourceAccountAuth.authorize st.auth witnessAliceId .current = .ok a' →
      LedgerState.authorizeAddress witnessCtx st witnessAlice.toStrKey .current =
        .ok { st with auth := a' } := by
    intro st a' hSa hAu
    simp [LedgerState.authorizeAddress, hSa, witnessAlice, StellarAsset.Address.toStrKey, hAu,
      Except.map, Except.mapError]
  have hAuthBob : ∀ (st : LedgerState.State) a',
      st.signedAuthorization = none →
      SourceAccountAuth.authorize st.auth witnessBobId .current = .ok a' →
      LedgerState.authorizeAddress witnessCtx st witnessBob.toStrKey .current =
        .ok { st with auth := a' } := by
    intro st a' hSa hAu
    simp [LedgerState.authorizeAddress, hSa, witnessBob, StellarAsset.Address.toStrKey, hAu,
      Except.map, Except.mapError]
  have hs1 : ∃ s1, setCap witnessCtx witnessInitState 1000 = .ok s1 ∧
      s1.signedAuthorization = none ∧
      s1.auth = witnessInitState.auth ∧
      s1.store = Host.Storage.updateSlot (fun _ => none)
        (witnessCtx.storage.slot .instance capKey) (some ⟨encodeI128 1000, none⟩) := by
    let s1Store := Host.Storage.updateSlot (fun (_ : Host.Storage.Slot Auth.ContractId RuntimeVal) => (none : Option (Host.Storage.Entry RuntimeVal)))
      (witnessCtx.storage.slot .instance capKey) (some ⟨encodeI128 1000, none⟩)
    refine ⟨{ witnessInitState with store := s1Store }, ?_, rfl, rfl, rfl⟩
    simp [setCap, f1000, SDK.Storage.set_spec, Host.Storage.put_contract_data_spec,
      (hEnf _).2, capCodec, witnessInitState, hTtlInst, s1Store,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
  obtain ⟨s1, hs1Ok, hs1Sa, hs1Auth, hs1Store⟩ := hs1
  have hs2 : ∃ s2, cappedMint witnessCtx s1 witnessAlice 600 = .ok s2 ∧
      s2.signedAuthorization = none ∧
      s2.auth = witnessInitState.auth ∧
      s2.store (witnessCtx.storage.slot .persistent (balanceKey witnessAlice)) =
        some ⟨encodeI128 600, some 100⟩ ∧
      s2.store (witnessCtx.storage.slot .persistent (balanceKey witnessBob)) = none ∧
      s2.store (witnessCtx.storage.slot .persistent totalSupplyKey) =
        some ⟨encodeI128 600, some 100⟩ ∧
      s2.store (witnessCtx.storage.slot .temporary (allowanceKey witnessAlice witnessBob)) = none := by
    let s2Store := Host.Storage.updateSlot
      (Host.Storage.updateSlot s1.store
        (witnessCtx.storage.slot .persistent totalSupplyKey)
        (some ⟨encodeI128 600, some 100⟩))
      (witnessCtx.storage.slot .persistent (balanceKey witnessAlice))
      (some ⟨encodeI128 600, some 100⟩)
    let s2 : LedgerState.State :=
      { s1 with
        store := s2Store
        events := SDK.Events.publish s1.events witnessCtx.contractId
          [.symbol "mint".toUTF8, witnessAlice.value] (encodeI128 600) }
    have hMintOk : cappedMint witnessCtx s1 witnessAlice 600 = .ok s2 := by
      simp [cappedMint, mint, increaseTotalSupply, updateBalances, creditBalance,
        totalSupply, balance, checkCap, queryCap, hs1Store, s2Store, s2,
        SDK.Storage.get_spec, SDK.Storage.set_spec, Host.Storage.put_contract_data_spec,
        (hEnf _).1, (hEnf _).2, capCodec, totalSupplyCodec, balanceCodec,
        Host.Storage.valueAt, Host.Storage.update_slot_same,
        Host.Storage.update_slot_other _ _ _ _ hNeCapSup,
        Host.Storage.update_slot_other _ _ _ _ hNeCapAlice,
        Host.Storage.update_slot_other _ _ _ _ hNeSupAlice,
        decodeSigned128_encodeI128 _ f1000, f600, hTtlPers,
        Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, Except.mapError]
    refine ⟨s2, hMintOk, hs1Sa, hs1Auth, ?_, ?_, ?_, ?_⟩
    · dsimp only [s2, s2Store]; rw [Host.Storage.update_slot_same]
    · dsimp only [s2, s2Store]; rw [hs1Store, Host.Storage.update_slot_other _ _ _ _ hNeAliceBob,
        Host.Storage.update_slot_other _ _ _ _ hNeSupBob,
        Host.Storage.update_slot_other _ _ _ _ hNeCapBob]
    · dsimp only [s2, s2Store]; rw [Host.Storage.update_slot_other _ _ _ _ hNeSupAlice.symm,
        Host.Storage.update_slot_same]
    · dsimp only [s2, s2Store]; rw [hs1Store,
        Host.Storage.update_slot_other _ _ _ _ (hPersAllow _).symm,
        Host.Storage.update_slot_other _ _ _ _ (hPersAllow _).symm,
        Host.Storage.update_slot_other _ _ _ _ (hInstAllow _).symm]
  obtain ⟨s2, hs2Ok, hs2Sa, hs2Auth, hs2Alice, hs2Bob, hs2Sup, hs2Allow⟩ := hs2
  have hs3 : ∃ s3, approve witnessCtx s2 witnessAlice witnessBob 250 500 = .ok s3 ∧
      s3.signedAuthorization = none ∧
      s3.store (witnessCtx.storage.slot .persistent (balanceKey witnessAlice)) =
        some ⟨encodeI128 600, some 100⟩ ∧
      s3.store (witnessCtx.storage.slot .persistent (balanceKey witnessBob)) = none ∧
      s3.store (witnessCtx.storage.slot .persistent totalSupplyKey) =
        some ⟨encodeI128 600, some 100⟩ ∧
      s3.store (witnessCtx.storage.slot .temporary (allowanceKey witnessAlice witnessBob)) =
        some ⟨encodeAllowanceData ⟨250, 500⟩, some 100⟩ := by
    let s3Store := Host.Storage.updateSlot s2.store
      (witnessCtx.storage.slot .temporary (allowanceKey witnessAlice witnessBob))
      (some ⟨encodeAllowanceData ⟨250, 500⟩, some 100⟩)
    let authAfter : SourceAccountAuth.State := ⟨witnessAliceId, [witnessInv],
      [⟨witnessGrant, [[]], [⟨witnessInv, some []⟩]⟩,
       ⟨witnessGrant, [], [⟨witnessInv, none⟩]⟩,
       ⟨witnessGrant, [], [⟨witnessInv, none⟩]⟩], []⟩
    let s3 : LedgerState.State :=
      { s2 with
        auth := authAfter
        store := s3Store
        events := SDK.Events.publish s2.events witnessCtx.contractId
          [.symbol "approve".toUTF8, witnessAlice.value, witnessBob.value]
          (.vector [encodeI128 250, .u32 (500 : UInt32).toBitVec]) }
    have hAuthS2 : LedgerState.authorizeAddress witnessCtx s2 witnessAlice.toStrKey .current =
        .ok { s2 with auth := authAfter } :=
      hAuthAlice s2 authAfter hs2Sa (by rw [hs2Auth]; exact hAInit)
    have hAppOk : approve witnessCtx s2 witnessAlice witnessBob 250 500 = .ok s3 := by
      simp [approve, setAllowance, hAuthS2, authAfter, s3Store, s3, f250, hs2Allow,
        SDK.Storage.set_spec, Host.Storage.put_contract_data_spec, (hEnf _).2, allowanceCodec,
        hTtlTemp, hTimeSeq, hTimeMax,
        Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
    refine ⟨s3, hAppOk, hs2Sa, ?_, ?_, ?_, ?_⟩
    · dsimp only [s3, s3Store]; rw [Host.Storage.update_slot_other _ _ _ _ (hPersAllow _), hs2Alice]
    · dsimp only [s3, s3Store]; rw [Host.Storage.update_slot_other _ _ _ _ (hPersAllow _), hs2Bob]
    · dsimp only [s3, s3Store]; rw [Host.Storage.update_slot_other _ _ _ _ (hPersAllow _), hs2Sup]
    · dsimp only [s3, s3Store]; rw [Host.Storage.update_slot_same]
  obtain ⟨s3, hs3Ok, hs3Sa, hs3Alice, hs3Bob, hs3Sup, hs3Allow⟩ := hs3
  let s3Bob := { s3 with auth := SourceAccountAuth.State.start witnessBobId witnessInv [witnessGrant] }
  have hs4 : ∃ s4, transferFrom witnessCtx s3Bob witnessBob witnessAlice witnessBob 150 = .ok s4 ∧
      s4.signedAuthorization = none ∧
      s4.store (witnessCtx.storage.slot .persistent (balanceKey witnessAlice)) =
        some ⟨encodeI128 450, some 100⟩ ∧
      s4.store (witnessCtx.storage.slot .persistent (balanceKey witnessBob)) =
        some ⟨encodeI128 150, some 100⟩ ∧
      s4.store (witnessCtx.storage.slot .persistent totalSupplyKey) =
        some ⟨encodeI128 600, some 100⟩ ∧
      s4.store (witnessCtx.storage.slot .temporary (allowanceKey witnessAlice witnessBob)) =
        some ⟨encodeAllowanceData ⟨100, 500⟩, some 100⟩ := by
    let s4Store := Host.Storage.updateSlot
      (Host.Storage.updateSlot
        (Host.Storage.updateSlot s3.store
          (witnessCtx.storage.slot .temporary (allowanceKey witnessAlice witnessBob))
          (some ⟨encodeAllowanceData ⟨100, 500⟩, some 100⟩))
        (witnessCtx.storage.slot .persistent (balanceKey witnessAlice))
        (some ⟨encodeI128 450, some 100⟩))
      (witnessCtx.storage.slot .persistent (balanceKey witnessBob))
      (some ⟨encodeI128 150, some 100⟩)
    let bobAuthed : SourceAccountAuth.State := ⟨witnessBobId, [witnessInv],
      [⟨witnessGrant, [[]], [⟨witnessInv, some []⟩]⟩], []⟩
    let s4 : LedgerState.State :=
      { s3Bob with
        auth := bobAuthed
        store := s4Store
        events := SDK.Events.publish s3Bob.events witnessCtx.contractId
          [.symbol "transfer".toUTF8, witnessAlice.value, witnessBob.value]
          (encodeI128 150) }
    have hAuthS3Bob : LedgerState.authorizeAddress witnessCtx s3Bob witnessBob.toStrKey .current =
        .ok { s3Bob with auth := bobAuthed } :=
      hAuthBob s3Bob bobAuthed hs3Sa hASingleBob
    have hTfOk : transferFrom witnessCtx s3Bob witnessBob witnessAlice witnessBob 150 = .ok s4 := by
      simp [transferFrom, spendAllowance, allowanceData, activeAllowanceData, setAllowance,
        updateBalances, debitBalance, creditBalance, balance,
        hAuthS3Bob, s3Bob, bobAuthed, s4Store, s4,
        SDK.Storage.get_spec, SDK.Storage.set_spec, Host.Storage.put_contract_data_spec,
        (hEnf _).1, (hEnf _).2, allowanceCodec, balanceCodec, Host.Storage.valueAt,
        hs3Allow, hs3Alice, hs3Bob,
        Host.Storage.update_slot_other _ _ _ _ (hPersAllow _),
        Host.Storage.update_slot_other _ _ _ _ hNeAliceBob,
        decodeAllowanceData_encode ⟨250, 500⟩ f250, decodeSigned128_encodeI128 600 f600,
        f100, f450, f150, hTtlTemp, hTtlPers, hTimeSeq, hTimeMax,
        Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, Except.mapError]
    refine ⟨s4, hTfOk, hs3Sa, ?_, ?_, ?_, ?_⟩
    · dsimp only [s4, s4Store]; rw [Host.Storage.update_slot_other _ _ _ _ hNeAliceBob.symm,
        Host.Storage.update_slot_same]
    · dsimp only [s4, s4Store]; rw [Host.Storage.update_slot_same]
    · dsimp only [s4, s4Store]; rw [Host.Storage.update_slot_other _ _ _ _ hNeSupBob.symm,
        Host.Storage.update_slot_other _ _ _ _ hNeSupAlice.symm,
        Host.Storage.update_slot_other _ _ _ _ (hPersAllow _), hs3Sup]
    · dsimp only [s4, s4Store]; rw [Host.Storage.update_slot_other _ _ _ _ (hPersAllow _).symm,
        Host.Storage.update_slot_other _ _ _ _ (hPersAllow _).symm,
        Host.Storage.update_slot_same]
  obtain ⟨s4, hs4Ok, hs4Sa, hs4Alice, hs4Bob, hs4Sup, hs4Allow⟩ := hs4
  let s4Alice := { s4 with auth := SourceAccountAuth.State.start witnessAliceId witnessInv [witnessGrant] }
  let s5Store := Host.Storage.updateSlot
    (Host.Storage.updateSlot s4.store
      (witnessCtx.storage.slot .persistent (balanceKey witnessAlice))
      (some ⟨encodeI128 400, some 100⟩))
    (witnessCtx.storage.slot .persistent totalSupplyKey)
    (some ⟨encodeI128 550, some 100⟩)
  let aliceAuthed : SourceAccountAuth.State := ⟨witnessAliceId, [witnessInv],
    [⟨witnessGrant, [[]], [⟨witnessInv, some []⟩]⟩], []⟩
  let s5 : LedgerState.State :=
    { s4Alice with
      auth := aliceAuthed
      store := s5Store
      events := SDK.Events.publish s4Alice.events witnessCtx.contractId
        [.symbol "burn".toUTF8, witnessAlice.value] (encodeI128 50) }
  have hAuthS4Alice : LedgerState.authorizeAddress witnessCtx s4Alice witnessAlice.toStrKey .current =
      .ok { s4Alice with auth := aliceAuthed } :=
    hAuthAlice s4Alice aliceAuthed hs4Sa hASingleAlice
  have hs5Ok : burn witnessCtx s4Alice witnessAlice 50 = .ok s5 := by
    simp [burn, updateBalances, debitBalance, decreaseTotalSupply, balance, totalSupply,
      hAuthS4Alice, s4Alice, aliceAuthed, s5Store, s5,
      SDK.Storage.get_spec, SDK.Storage.set_spec, Host.Storage.put_contract_data_spec,
      (hEnf _).1, (hEnf _).2, balanceCodec, totalSupplyCodec, Host.Storage.valueAt,
      hs4Alice, hs4Sup, Host.Storage.update_slot_other _ _ _ _ hNeSupAlice.symm,
      decodeSigned128_encodeI128 450 f450, decodeSigned128_encodeI128 600 f600,
      f400, f550, hTtlPers,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, Except.mapError]
  have hBalA : balOf witnessCtx.contractId s5.store witnessAlice = 400 := by
    dsimp only [balOf, Host.Storage.valueAt, s5, s5Store]
    rw [hSlotEq, Host.Storage.update_slot_other _ _ _ _ hNeSupAlice, Host.Storage.update_slot_same]
    simp [decodeSigned128_encodeI128 400 f400]
  have hBalB : balOf witnessCtx.contractId s5.store witnessBob = 150 := by
    dsimp only [balOf, Host.Storage.valueAt, s5, s5Store]
    rw [hSlotEq, Host.Storage.update_slot_other _ _ _ _ hNeSupBob,
      Host.Storage.update_slot_other _ _ _ _ hNeAliceBob, hs4Bob]
    simp [decodeSigned128_encodeI128 150 f150]
  have hAllow : allowanceOf witnessCtx.contractId witnessCtx.time s5.store
      witnessAlice witnessBob = 100 := by
    dsimp only [allowanceOf, allowanceDataOf, Host.Storage.valueAt, s5, s5Store]
    rw [hSlotEq, Host.Storage.update_slot_other _ _ _ _ (hPersAllow _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hPersAllow _).symm, hs4Allow]
    simp [decodeAllowanceData_encode ⟨100, 500⟩ f100, activeAllowanceData, hTimeSeq]
  have hSup : supplyOf witnessCtx.contractId s5.store = 550 := by
    dsimp only [supplyOf, Host.Storage.valueAt, s5, s5Store]
    rw [hSlotEq, Host.Storage.update_slot_same]
    simp [decodeSigned128_encodeI128 550 f550]
  exact ⟨s1, s2, s3, s4, s5, hs1Ok, hs2Ok, hs3Ok, hs4Ok, hs5Ok, hBalA, hBalB, hAllow, hSup⟩

#assert_module_standard_axioms

end SorobanLean.OpenZeppelin.FungibleToken
