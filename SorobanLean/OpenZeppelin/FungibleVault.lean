import SorobanLean.Host.StellarAsset
import SorobanLean.OpenZeppelin.FungibleToken
import SorobanLean.SDK.Address
import SorobanLean.SDK.Events
import SorobanLean.SDK.Storage
import SorobanLean.ProofAudit

/-!
# OpenZeppelin Stellar `0.8.0` SEP-41 / ERC-4626 `FungibleVault` & `CappedVault`

Formal Soroban model of OpenZeppelin Stellar `stellar-tokens` `0.8.0`
(`src/vault/{mod,storage}.rs`) over `SorobanLean.Host.LedgerState` and
`SorobanLean.Host.StellarAsset` (underlying SAC asset):

* `.instance` configuration storage: `AssetAddress` (`setAsset` once-only, `queryAsset`) and
  `VirtualDecimalsOffset` (`setDecimalsOffset` once-only with `offset ≤ 10`,
  `getDecimalsOffset` defaulting to `0`).
* Exact virtual-offset conversion math (`virtualShares = 10^offset`,
  `effectiveAssets = A + 1`, `effectiveSupply = S + 10^offset`, `mulDivFloorNonneg`,
  `mulDivCeilNonneg`, `previewDeposit`, `previewMint`, `previewWithdraw`, `previewRedeem`,
  `maxMintUnderSupplyBound`).
* Stateful host/accounting operations `deposit`, `mint`, `withdraw`, `redeem`, `cappedDeposit`,
  and `cappedMint` with `operator` authorization, non-negative amount guards, virtual-supply
  exit-lock prevention (`totalSupply' + 10^offset ≤ 2^127 - 1`), `CappedVault` share cap checks,
  `VaultZeroShares` / `VaultZeroAssets` guards, cross-contract underlying SAC transfers, vault
  share `Balance` / `TotalSupply` updates, and `"deposit"` / `"withdraw"` event emission.
-/

namespace SorobanLean.OpenZeppelin.FungibleVault

open SorobanLean.Host
open SorobanLean.OpenZeppelin.FungibleToken (FitsI128 maxI128 encodeI128 ofSdkStorageError)

/-! ## Constants & OpenZeppelin `0.8.0` `VaultTokenError` Codes (`400..412`) -/

def MAX_DECIMALS_OFFSET : UInt32 := 10

def vaultAssetAddressNotSet : HostError := .contractError 400
def vaultAssetAddressAlreadySet : HostError := .contractError 401
def vaultVirtualDecimalsOffsetAlreadySet : HostError := .contractError 402
def vaultInvalidAssetsAmount : HostError := .contractError 403
def vaultInvalidSharesAmount : HostError := .contractError 404
def vaultExceededMaxDeposit : HostError := .contractError 405
def vaultExceededMaxMint : HostError := .contractError 406
def vaultExceededMaxWithdraw : HostError := .contractError 407
def vaultExceededMaxRedeem : HostError := .contractError 408
def vaultMaxDecimalsOffsetExceeded : HostError := .contractError 409
def mathOverflow : HostError := .contractError 410
def vaultZeroShares : HostError := .contractError 411
def vaultZeroAssets : HostError := .contractError 412

/-! ## Storage Keys, Codecs, and Projections (`VaultStorageKey`) -/

def assetAddressKey : RuntimeVal := .vector [.symbol "AssetAddress".toUTF8]
def virtualDecimalsOffsetKey : RuntimeVal := .vector [.symbol "VirtualDecimalsOffset".toUTF8]

theorem assetAddressKey_ne_virtualDecimalsOffsetKey :
    assetAddressKey ≠ virtualDecimalsOffsetKey := by
  intro h
  have hNe : "AssetAddress".toByteArray ≠ "VirtualDecimalsOffset".toByteArray := by decide
  simp [assetAddressKey, virtualDecimalsOffsetKey] at h
  exact hNe h

theorem assetAddressKey_ne_capKey :
    assetAddressKey ≠ FungibleToken.capKey := by
  intro h
  have hNe : "AssetAddress".toByteArray ≠ "Cap".toByteArray := by decide
  simp [assetAddressKey, FungibleToken.capKey] at h
  exact hNe h

theorem virtualDecimalsOffsetKey_ne_capKey :
    virtualDecimalsOffsetKey ≠ FungibleToken.capKey := by
  intro h
  have hNe : "VirtualDecimalsOffset".toByteArray ≠ "Cap".toByteArray := by decide
  simp [virtualDecimalsOffsetKey, FungibleToken.capKey] at h
  exact hNe h

def encodeU32 (v : UInt32) : RuntimeVal := .u32 v.toBitVec

def decodeU32 : RuntimeVal → Except HostError UInt32
  | .u32 bits => .ok (UInt32.ofBitVec bits)
  | _ => .error HostError.unexpectedType

@[simp] theorem decodeU32_encodeU32 (v : UInt32) : decodeU32 (encodeU32 v) = .ok v := by
  cases v; rfl

@[simp] theorem address_decode_encode (a : StellarAsset.Address) :
    StellarAsset.address a.value = .ok a := by
  cases a <;> rfl

def assetAddressCodec :
    SDK.Storage.Codec Unit RuntimeVal StellarAsset.Address RuntimeVal HostError where
  encodeKey _ := assetAddressKey
  encodeValue a := a.value
  decodeValue := StellarAsset.address

def decimalsOffsetCodec :
    SDK.Storage.Codec Unit RuntimeVal UInt32 RuntimeVal HostError where
  encodeKey _ := virtualDecimalsOffsetKey
  encodeValue := encodeU32
  decodeValue := decodeU32

def assetOf (contractId : Auth.ContractId) (store : LedgerState.Store) :
    Option StellarAsset.Address :=
  match Host.Storage.valueAt store ⟨contractId, .instance, assetAddressKey⟩ with
  | some raw =>
    match StellarAsset.address raw with
    | .ok a => some a
    | .error _ => none
  | none => none

def decimalsOffsetOf (contractId : Auth.ContractId) (store : LedgerState.Store) : UInt32 :=
  match Host.Storage.valueAt store ⟨contractId, .instance, virtualDecimalsOffsetKey⟩ with
  | some raw =>
    match decodeU32 raw with
    | .ok off => off
    | .error _ => 0
  | none => 0

theorem assetOf_congr {contractId : Auth.ContractId} {s₁ s₂ : LedgerState.Store}
    (h : s₁ ⟨contractId, .instance, assetAddressKey⟩ =
         s₂ ⟨contractId, .instance, assetAddressKey⟩) :
    assetOf contractId s₁ = assetOf contractId s₂ := by
  simp [assetOf, Host.Storage.valueAt, h]

theorem decimalsOffsetOf_congr {contractId : Auth.ContractId} {s₁ s₂ : LedgerState.Store}
    (h : s₁ ⟨contractId, .instance, virtualDecimalsOffsetKey⟩ =
         s₂ ⟨contractId, .instance, virtualDecimalsOffsetKey⟩) :
    decimalsOffsetOf contractId s₁ = decimalsOffsetOf contractId s₂ := by
  simp [decimalsOffsetOf, Host.Storage.valueAt, h]

/--Underlying SAC contract balance projection (`0` when uninitialized or malformed). -/
def sacContractBalOf (sacId : Auth.ContractId) (store : LedgerState.Store)
    (cid : Auth.ContractId) : Int :=
  match Host.Storage.valueAt store ⟨sacId, .persistent, SacContractBalance.key cid⟩ with
  | some raw =>
    match SacContractBalance.decode raw with
    | .ok val => val.amount
    | .error _ => 0
  | none => 0

/-- Classic account / trustline balance projection for an underlying SAC asset. -/
def sacClassicBalOf (asset : ContractId.Asset) (classic : SacClassic.State)
    (aid : BitVec 256) : Int :=
  match SacClassic.issuer asset with
  | none => (classic.accounts aid).elim 0 (·.balance)
  | some issuerId =>
    if issuerId = aid then SacClassic.maxI64
    else (classic.trustlines asset aid).elim 0 (·.balance)

/-- Unified underlying SAC balance projection across both classic accounts and contracts. -/
def sacBalOf (sacId : Auth.ContractId) (asset : ContractId.Asset)
    (state : LedgerState.State) : StellarAsset.Address → Int
  | .contract cid => sacContractBalOf sacId state.store cid
  | .account aid => sacClassicBalOf asset state.classic aid

theorem sacContractBalOf_congr {sacId cid : Auth.ContractId} {s₁ s₂ : LedgerState.Store}
    (h : s₁ ⟨sacId, .persistent, SacContractBalance.key cid⟩ =
         s₂ ⟨sacId, .persistent, SacContractBalance.key cid⟩) :
    sacContractBalOf sacId s₁ cid = sacContractBalOf sacId s₂ cid := by
  simp [sacContractBalOf, Host.Storage.valueAt, h]

theorem sacContractBalOf_of_read {sacCtx : LedgerState.StorageContext} {store : LedgerState.Store}
    {cid : Auth.ContractId} {opt : Option SacContractBalance.BalanceValue}
    (hRead : SacContractBalance.read sacCtx store cid = .ok opt) :
    sacContractBalOf sacCtx.currentContract store cid = opt.elim 0 (·.amount) := by
  have hVal := SacContractBalance.read_eq_ok_valueAt hRead
  have hSlot :
      (⟨sacCtx.currentContract, .persistent, SacContractBalance.key cid⟩ :
        Host.Storage.Slot Auth.ContractId RuntimeVal) =
        sacCtx.slot .persistent (SacContractBalance.key cid) := rfl
  cases opt with
  | none =>
    dsimp only at hVal
    unfold sacContractBalOf
    rw [hSlot, hVal]
    rfl
  | some v =>
    obtain ⟨raw, hRaw, hDec⟩ := hVal
    unfold sacContractBalOf
    rw [hSlot, hRaw]
    simp [hDec]

/-! ## Initialization & Configuration Operations (`setAsset`, `queryAsset`, `setDecimalsOffset`, `getDecimalsOffset`) -/

def setAsset (ctx : LedgerState.Context) (state : LedgerState.State)
    (asset : StellarAsset.Address) : Except HostError LedgerState.State := do
  let alreadySet ←
    (SDK.Storage.has ctx.storage state.store .instance assetAddressCodec ()).mapError
      HostError.ofStorageError
  if alreadySet then throw vaultAssetAddressAlreadySet
  let store ←
    (SDK.Storage.set ctx.storage state.store .instance assetAddressCodec () asset).mapError
      HostError.ofStorageError
  return { state with store }

def queryAsset (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except HostError StellarAsset.Address := do
  match ← (SDK.Storage.get ctx.storage state.store .instance assetAddressCodec ()).mapError
      ofSdkStorageError with
  | some addr => return addr
  | none => throw vaultAssetAddressNotSet

def querySacId (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except HostError Auth.ContractId := do
  match ← queryAsset ctx state with
  | .contract sacId => return sacId
  | .account _ => throw HostError.unexpectedType

def setDecimalsOffset (ctx : LedgerState.Context) (state : LedgerState.State)
    (offset : UInt32) : Except HostError LedgerState.State := do
  if MAX_DECIMALS_OFFSET < offset then throw vaultMaxDecimalsOffsetExceeded
  let alreadySet ←
    (SDK.Storage.has ctx.storage state.store .instance decimalsOffsetCodec ()).mapError
      HostError.ofStorageError
  if alreadySet then throw vaultVirtualDecimalsOffsetAlreadySet
  let store ←
    (SDK.Storage.set ctx.storage state.store .instance decimalsOffsetCodec () offset).mapError
      HostError.ofStorageError
  return { state with store }

def getDecimalsOffset (ctx : LedgerState.Context) (state : LedgerState.State) :
    Except HostError UInt32 := do
  let opt ← (SDK.Storage.get ctx.storage state.store .instance decimalsOffsetCodec ()).mapError
    ofSdkStorageError
  return opt.getD 0

theorem queryAsset_ok_eq_assetOf {ctx : LedgerState.Context} {state : LedgerState.State}
    {addr : StellarAsset.Address} (ok : queryAsset ctx state = .ok addr) :
    assetOf ctx.contractId state.store = some addr := by
  unfold queryAsset at ok
  obtain ⟨opt, hGet, ok⟩ := successfulBind ok
  have hRaw : SDK.Storage.get ctx.storage state.store .instance assetAddressCodec () = .ok opt := by
    cases h : SDK.Storage.get ctx.storage state.store .instance assetAddressCodec () <;>
      simp [h, Except.mapError] at hGet
    exact congrArg Except.ok hGet
  rw [SDK.Storage.get_spec] at hRaw
  cases hEnf : Host.Storage.enforce ctx.storage
      (ctx.storage.slot .instance assetAddressKey) .readOnly with
  | error _ => simp [assetAddressCodec, hEnf] at hRaw
  | ok _ =>
    simp only [assetAddressCodec, hEnf] at hRaw
    cases opt with
    | none => simp [throw, throwThe, MonadExceptOf.throw] at ok
    | some a =>
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at ok
      subst a
      cases hVal : Host.Storage.valueAt state.store (ctx.storage.slot .instance assetAddressKey) with
      | none => simp [hVal] at hRaw
      | some raw =>
        simp only [hVal] at hRaw
        cases hDec : StellarAsset.address raw with
        | error _ => simp [hDec, Except.map, Except.mapError] at hRaw
        | ok decoded =>
          simp [hDec, Except.map, Except.mapError] at hRaw
          subst decoded
          simp [assetOf, LedgerState.Context.contractId, Host.Storage.Context.slot] at hVal ⊢
          simp [hVal, hDec]

theorem getDecimalsOffset_ok_eq_decimalsOffsetOf {ctx : LedgerState.Context}
    {state : LedgerState.State} {off : UInt32}
    (ok : getDecimalsOffset ctx state = .ok off) :
    off = decimalsOffsetOf ctx.contractId state.store := by
  unfold getDecimalsOffset at ok
  obtain ⟨opt, hGet, hDone⟩ := successfulBind ok
  cases hDone
  have hRaw : SDK.Storage.get ctx.storage state.store .instance decimalsOffsetCodec () = .ok opt := by
    cases h : SDK.Storage.get ctx.storage state.store .instance decimalsOffsetCodec () <;>
      simp [h, Except.mapError] at hGet
    exact congrArg Except.ok hGet
  rw [SDK.Storage.get_spec] at hRaw
  cases hEnf : Host.Storage.enforce ctx.storage
      (ctx.storage.slot .instance virtualDecimalsOffsetKey) .readOnly with
  | error _ => simp [decimalsOffsetCodec, hEnf] at hRaw
  | ok _ =>
    simp only [decimalsOffsetCodec, hEnf] at hRaw
    cases hVal : Host.Storage.valueAt state.store
        (ctx.storage.slot .instance virtualDecimalsOffsetKey) with
    | none =>
      simp [hVal] at hRaw; subst opt
      simp [decimalsOffsetOf, LedgerState.Context.contractId, Host.Storage.Context.slot] at hVal ⊢
      simp [hVal]
    | some raw =>
      simp only [hVal] at hRaw
      cases hDec : decodeU32 raw with
      | error _ => simp [hDec, Except.map, Except.mapError] at hRaw
      | ok u =>
        simp [hDec, Except.map, Except.mapError] at hRaw
        subst opt
        simp [decimalsOffsetOf, LedgerState.Context.contractId, Host.Storage.Context.slot] at hVal ⊢
        simp [hVal, hDec]

theorem setAsset_already_set_rejected (ctx : LedgerState.Context) (state : LedgerState.State)
    (asset : StellarAsset.Address)
    (already : SDK.Storage.has ctx.storage state.store .instance assetAddressCodec () = .ok true) :
    setAsset ctx state asset = .error vaultAssetAddressAlreadySet := by
  simp [setAsset, already, Except.mapError, Bind.bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

theorem setDecimalsOffset_exceeded_rejected (ctx : LedgerState.Context) (state : LedgerState.State)
    (offset : UInt32) (exceeded : MAX_DECIMALS_OFFSET < offset) :
    setDecimalsOffset ctx state offset = .error vaultMaxDecimalsOffsetExceeded := by
  simp [setDecimalsOffset, exceeded, Bind.bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

theorem setDecimalsOffset_already_set_rejected (ctx : LedgerState.Context)
    (state : LedgerState.State) (offset : UInt32) (valid : offset ≤ MAX_DECIMALS_OFFSET)
    (already : SDK.Storage.has ctx.storage state.store .instance decimalsOffsetCodec () = .ok true) :
    setDecimalsOffset ctx state offset = .error vaultVirtualDecimalsOffsetAlreadySet := by
  simp [setDecimalsOffset, UInt32.not_lt.mpr valid, already, Except.mapError, Bind.bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

theorem setDecimalsOffset_effect {ctx : LedgerState.Context} {state next : LedgerState.State}
    {offset : UInt32} (ok : setDecimalsOffset ctx state offset = .ok next) :
    offset ≤ MAX_DECIMALS_OFFSET ∧
    decimalsOffsetOf ctx.contractId next.store = offset ∧
    (∀ slot, slot ≠ ctx.storage.slot .instance virtualDecimalsOffsetKey →
      next.store slot = state.store slot) := by
  unfold setDecimalsOffset at ok
  by_cases hEx : MAX_DECIMALS_OFFSET < offset
  · simp [hEx, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hEx, ↓reduceIte] at ok
    obtain ⟨already, _, ok⟩ := successfulBind ok
    cases already with
    | true => simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at ok
      obtain ⟨store, hSet, hDone⟩ := successfulBind ok
      cases hDone
      have hPut := Host.Storage.put_contract_data_effect _ _ _ _ _ _ (mapError_eq_ok hSet)
      dsimp [decimalsOffsetCodec] at hPut
      have hRead : decimalsOffsetOf ctx.contractId store = offset := by
        unfold decimalsOffsetOf
        have hVal : Host.Storage.valueAt store ⟨ctx.contractId, .instance, virtualDecimalsOffsetKey⟩ =
            some (encodeU32 offset) := hPut.1
        rw [hVal]; simp
      exact ⟨UInt32.not_lt.mp hEx, hRead, hPut.2.2⟩

/-! ## Exact Virtual-Offset Conversion Math & Pure Lean 4 `Int` Division Theorems -/

def virtualShares (offset : Nat) : Int := (10 : Int) ^ offset

def effectiveAssets (totalAssets : Int) : Int := totalAssets + 1

def effectiveSupply (totalSupply : Int) (offset : Nat) : Int :=
  totalSupply + virtualShares offset

def mulDivFloorNonneg (x y d : Int) : Int := (x * y) / d

def mulDivCeilNonneg (x y d : Int) : Int := (x * y + d - 1) / d

def previewDeposit (totalAssets totalSupply : Int) (offset : Nat) (assets : Int) : Int :=
  if assets = 0 then 0
  else mulDivFloorNonneg assets (effectiveSupply totalSupply offset) (effectiveAssets totalAssets)

def previewMint (totalAssets totalSupply : Int) (offset : Nat) (shares : Int) : Int :=
  if shares = 0 then 0
  else mulDivCeilNonneg shares (effectiveAssets totalAssets) (effectiveSupply totalSupply offset)

def previewWithdraw (totalAssets totalSupply : Int) (offset : Nat) (assets : Int) : Int :=
  if assets = 0 then 0
  else mulDivCeilNonneg assets (effectiveSupply totalSupply offset) (effectiveAssets totalAssets)

def previewRedeem (totalAssets totalSupply : Int) (offset : Nat) (shares : Int) : Int :=
  if shares = 0 then 0
  else mulDivFloorNonneg shares (effectiveAssets totalAssets) (effectiveSupply totalSupply offset)

abbrev convertToShares := previewDeposit
abbrev convertToAssets := previewRedeem

def maxMintUnderSupplyBound (totalSupply : Int) (offset : Nat) : Int :=
  max 0 (maxI128 - virtualShares offset - totalSupply)

theorem virtualShares_pos (offset : Nat) : 1 ≤ virtualShares offset := by
  unfold virtualShares
  induction offset with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ]
    omega

theorem virtualShares_le_of_le {a b : Nat} (h : a ≤ b) :
    virtualShares a ≤ virtualShares b := by
  induction h with
  | refl => exact Int.le_refl _
  | @step m _ ih =>
    have hPos : 1 ≤ virtualShares m := virtualShares_pos m
    unfold virtualShares at ih hPos ⊢
    rw [Int.pow_succ]
    omega

theorem virtualShares_le_ten_pow_ten {offset : Nat} (h : offset ≤ 10) :
    virtualShares offset ≤ (10 : Int) ^ 10 :=
  virtualShares_le_of_le h

theorem effectiveAssets_pos {totalAssets : Int} (h : 0 ≤ totalAssets) :
    1 ≤ effectiveAssets totalAssets := by
  unfold effectiveAssets; omega

theorem effectiveSupply_pos {totalSupply : Int} (h : 0 ≤ totalSupply) (offset : Nat) :
    1 ≤ effectiveSupply totalSupply offset := by
  unfold effectiveSupply
  have hVirt := virtualShares_pos offset
  omega

theorem maxMintUnderSupplyBound_nonneg (totalSupply : Int) (offset : Nat) :
    0 ≤ maxMintUnderSupplyBound totalSupply offset := by
  unfold maxMintUnderSupplyBound
  exact Int.le_max_left 0 _

theorem maxMintUnderSupplyBound_le {totalSupply shares : Int} {offset : Nat}
    (_hSharesNonneg : 0 ≤ shares)
    (hBoundOk : totalSupply + virtualShares offset ≤ maxI128)
    (hLe : shares ≤ maxMintUnderSupplyBound totalSupply offset) :
    totalSupply + shares + virtualShares offset ≤ maxI128 := by
  unfold maxMintUnderSupplyBound at hLe
  have hMaxEq : max 0 (maxI128 - virtualShares offset - totalSupply) =
      maxI128 - virtualShares offset - totalSupply :=
    Int.max_eq_right (by omega)
  rw [hMaxEq] at hLe
  omega

/-- Euclidean floor product bound: `(n / d) * d ≤ n` for `0 < d`. -/
theorem ediv_mul_le (n : Int) {d : Int} (hd : 0 < d) : (n / d) * d ≤ n := by
  rw [Int.mul_comm]
  exact Int.mul_ediv_self_le (by omega)

/-- Strict upper Euclidean quotient bound: `n < (n / d + 1) * d` for `0 < d`. -/
theorem lt_ediv_add_one_mul (n : Int) {d : Int} (hd : 0 < d) : n < (n / d + 1) * d :=
  Int.lt_ediv_add_one_mul_self n hd

/-- Quotient upper bound from product upper bound: `n ≤ c * d → n / d ≤ c` for `0 < d`. -/
theorem ediv_le_of_le_mul {n c d : Int} (hd : 0 < d) (h : n ≤ c * d) : n / d ≤ c := by
  have h1 : n / d ≤ (c * d) / d := Int.ediv_le_ediv hd h
  rw [Int.mul_ediv_cancel c (by omega)] at h1
  exact h1

/-- Quotient lower bound from product lower bound: `c * d ≤ n → c ≤ n / d` for `0 < d`. -/
theorem le_ediv_of_mul_le {c n d : Int} (hd : 0 < d) (h : c * d ≤ n) : c ≤ n / d := by
  have h1 : (c * d) / d ≤ n / d := Int.ediv_le_ediv hd h
  rw [Int.mul_ediv_cancel c (by omega)] at h1
  exact h1

/-- Exact zero-quotient characterization for non-negative dividends and positive divisors. -/
theorem ediv_eq_zero_iff {n d : Int} (hn : 0 ≤ n) (hd : 0 < d) :
    n / d = 0 ↔ n < d := by
  constructor
  · intro hZero
    have hLt := lt_ediv_add_one_mul n hd
    rw [hZero, Int.zero_add, Int.one_mul] at hLt
    exact hLt
  · intro hLt
    have hGe0 : 0 ≤ n / d := Int.ediv_nonneg hn (by omega)
    have hNotGe1 : ¬(1 ≤ n / d) := by
      intro hGe1
      have hMul : 1 * d ≤ (n / d) * d := Int.mul_le_mul_of_nonneg_right hGe1 (by omega)
      have hLe : (n / d) * d ≤ n := ediv_mul_le n hd
      rw [Int.one_mul] at hMul
      omega
    omega

theorem mulDivFloorNonneg_nonneg {x y d : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 < d) :
    0 ≤ mulDivFloorNonneg x y d := by
  unfold mulDivFloorNonneg
  exact Int.ediv_nonneg (Int.mul_nonneg hx hy) (by omega)

/-- Exact ceiling division characterization required for OpenZeppelin ERC-4626 `Rounding::Ceil`:
for `0 ≤ x`, `0 ≤ y`, `0 < d`, `q = (x * y + d - 1) / d` is non-negative and is the unique
integer satisfying `(q - 1) * d < x * y ∧ x * y ≤ q * d`. -/
theorem mulDivCeilNonneg_spec {x y d : Int} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : 0 < d) :
    let q := mulDivCeilNonneg x y d
    0 ≤ q ∧ (q - 1) * d < x * y ∧ x * y ≤ q * d := by
  dsimp only
  have hProd : 0 ≤ x * y := Int.mul_nonneg hx hy
  have hNum : 0 ≤ x * y + d - 1 := by omega
  have hNonneg : 0 ≤ mulDivCeilNonneg x y d :=
    Int.ediv_nonneg hNum (by omega)
  have hLe : mulDivCeilNonneg x y d * d ≤ x * y + d - 1 :=
    ediv_mul_le (x * y + d - 1) hd
  have hLt : x * y + d - 1 < (mulDivCeilNonneg x y d + 1) * d :=
    lt_ediv_add_one_mul (x * y + d - 1) hd
  rw [Int.add_mul, Int.one_mul] at hLt
  have hSub : (mulDivCeilNonneg x y d - 1) * d = mulDivCeilNonneg x y d * d - d := by
    rw [Int.sub_mul, Int.one_mul]
  exact ⟨hNonneg, by omega, by omega⟩

theorem previewDeposit_nonneg {A S : Int} (hA : 0 ≤ A) (hS : 0 ≤ S) (offset : Nat)
    {a : Int} (ha : 0 ≤ a) :
    0 ≤ previewDeposit A S offset a := by
  unfold previewDeposit
  split
  · omega
  · have hEA := effectiveAssets_pos hA
    have hES := effectiveSupply_pos hS offset
    exact mulDivFloorNonneg_nonneg ha (by omega) (by omega)

theorem previewMint_nonneg {A S : Int} (hA : 0 ≤ A) (hS : 0 ≤ S) (offset : Nat)
    {s : Int} (hs : 0 ≤ s) :
    0 ≤ previewMint A S offset s := by
  unfold previewMint
  split
  · omega
  · have hEA := effectiveAssets_pos hA
    have hES := effectiveSupply_pos hS offset
    exact (mulDivCeilNonneg_spec hs (by omega) (by omega)).1

theorem previewWithdraw_nonneg {A S : Int} (hA : 0 ≤ A) (hS : 0 ≤ S) (offset : Nat)
    {a : Int} (ha : 0 ≤ a) :
    0 ≤ previewWithdraw A S offset a := by
  unfold previewWithdraw
  split
  · omega
  · have hEA := effectiveAssets_pos hA
    have hES := effectiveSupply_pos hS offset
    exact (mulDivCeilNonneg_spec ha (by omega) (by omega)).1

theorem previewRedeem_nonneg {A S : Int} (hA : 0 ≤ A) (hS : 0 ≤ S) (offset : Nat)
    {s : Int} (hs : 0 ≤ s) :
    0 ≤ previewRedeem A S offset s := by
  unfold previewRedeem
  split
  · omega
  · have hEA := effectiveAssets_pos hA
    have hES := effectiveSupply_pos hS offset
    exact mulDivFloorNonneg_nonneg hs (by omega) (by omega)

theorem previewDeposit_mul_le {A S : Int} (hA : 0 ≤ A) (hS : 0 ≤ S) (offset : Nat)
    {a : Int} (ha : 0 ≤ a) :
    previewDeposit A S offset a * effectiveAssets A ≤ a * effectiveSupply S offset := by
  have _ := hS
  have _ := ha
  unfold previewDeposit mulDivFloorNonneg
  split
  · rename_i hZero
    subst hZero
    simp
  · have hEA := effectiveAssets_pos hA
    exact ediv_mul_le (a * effectiveSupply S offset) (by omega)

theorem le_previewMint_mul {A S : Int} (hA : 0 ≤ A) (hS : 0 ≤ S) (offset : Nat)
    {s : Int} (hs : 0 ≤ s) :
    s * effectiveAssets A ≤ previewMint A S offset s * effectiveSupply S offset := by
  unfold previewMint
  split
  · rename_i hZero
    subst hZero
    simp
  · have hEA := effectiveAssets_pos hA
    have hES := effectiveSupply_pos hS offset
    exact (mulDivCeilNonneg_spec hs (by omega) (by omega)).2.2

theorem le_previewWithdraw_mul {A S : Int} (hA : 0 ≤ A) (hS : 0 ≤ S) (offset : Nat)
    {a : Int} (ha : 0 ≤ a) :
    a * effectiveSupply S offset ≤ previewWithdraw A S offset a * effectiveAssets A := by
  unfold previewWithdraw
  split
  · rename_i hZero
    subst hZero
    simp
  · have hEA := effectiveAssets_pos hA
    have hES := effectiveSupply_pos hS offset
    exact (mulDivCeilNonneg_spec ha (by omega) (by omega)).2.2

/-! ## Cross-Contract SAC Helpers & Stateful Vault Entrypoints -/

def sacContext (vaultCtx : LedgerState.Context) (sacId : Auth.ContractId) :
    LedgerState.Context :=
  { vaultCtx with storage := { vaultCtx.storage with currentContract := sacId } }

/-- Execute an underlying SAC sub-invocation from `vaultId` with Soroban non-reentrancy and
call-stack frame push/pop (`InvokerAuth` & sub-invocation `SourceAccountAuth`). -/
def callSac {α : Type} (vaultId sacId : Auth.ContractId) (func : String) (args : List RuntimeVal)
    (state : LedgerState.State)
    (op : LedgerState.State → Except HostError (α × LedgerState.State)) :
    Except HostError (α × LedgerState.State) := do
  if sacId = vaultId then throw (.hostError 2 6)
  LedgerState.checkReentry .prohibited state.activeFrames sacId
  let pushed := LedgerState.pushAuthFrame ⟨sacId, func, args⟩ state
  let (val, child) ← op pushed
  return (val, LedgerState.popAuthFrame child)

def totalAssets (vaultCtx : LedgerState.Context) (state : LedgerState.State) :
    Except HostError (Int × LedgerState.State) := do
  let sacId ← querySacId vaultCtx state
  let sacCtx := sacContext vaultCtx sacId
  let vaultAddr : StellarAsset.Address := .contract vaultCtx.contractId
  callSac vaultCtx.contractId sacId "balance" [vaultAddr.value] state
    (StellarAsset.balance sacCtx · vaultAddr)

def sacTransferIn (vaultCtx : LedgerState.Context) (state : LedgerState.State)
    (sacId : Auth.ContractId) (fromAddr operator : StellarAsset.Address) (assets : Int) :
    Except HostError LedgerState.State := do
  let sacCtx := sacContext vaultCtx sacId
  let vaultAddr : StellarAsset.Address := .contract vaultCtx.contractId
  if operator = fromAddr then
    let ((), next) ← callSac vaultCtx.contractId sacId "transfer"
      [fromAddr.value, vaultAddr.value, StellarAsset.intValue assets] state
      (fun s => (StellarAsset.transfer sacCtx s fromAddr vaultAddr none assets).map ((), ·))
    return next
  else
    let ((), next) ← callSac vaultCtx.contractId sacId "transfer_from"
      [operator.value, fromAddr.value, vaultAddr.value, StellarAsset.intValue assets] state
      (fun s =>
        (StellarAsset.transferFrom sacCtx s operator fromAddr vaultAddr assets).map ((), ·))
    return next

def sacTransferOut (vaultCtx : LedgerState.Context) (state : LedgerState.State)
    (sacId : Auth.ContractId) (receiver : StellarAsset.Address) (assets : Int) :
    Except HostError LedgerState.State := do
  let sacCtx := sacContext vaultCtx sacId
  let vaultAddr : StellarAsset.Address := .contract vaultCtx.contractId
  let ((), next) ← callSac vaultCtx.contractId sacId "transfer"
    [vaultAddr.value, receiver.value, StellarAsset.intValue assets] state
    (fun s => (StellarAsset.transfer sacCtx s vaultAddr receiver none assets).map ((), ·))
  return next

def checkedConvertToShares (vaultCtx : LedgerState.Context) (state : LedgerState.State)
    (assets : Int) (roundUp : Bool) : Except HostError (Int × LedgerState.State) := do
  if assets < 0 then throw vaultInvalidAssetsAmount
  if assets = 0 then return (0, state)
  let offset ← getDecimalsOffset vaultCtx state
  if MAX_DECIMALS_OFFSET < offset then throw mathOverflow
  let supply ← FungibleToken.totalSupply vaultCtx state
  if supply < 0 then throw mathOverflow
  let effSupply := effectiveSupply supply offset.toNat
  if !(FitsI128 effSupply) then throw mathOverflow
  let (curAssets, s1) ← totalAssets vaultCtx state
  if curAssets < 0 then throw mathOverflow
  let effAssets := effectiveAssets curAssets
  if !(FitsI128 effAssets) then throw mathOverflow
  let shares :=
    if roundUp then previewWithdraw curAssets supply offset.toNat assets
    else previewDeposit curAssets supply offset.toNat assets
  if !(FitsI128 shares) then throw mathOverflow
  return (shares, s1)

def checkedConvertToAssets (vaultCtx : LedgerState.Context) (state : LedgerState.State)
    (shares : Int) (roundUp : Bool) : Except HostError (Int × LedgerState.State) := do
  if shares < 0 then throw vaultInvalidSharesAmount
  if shares = 0 then return (0, state)
  let (curAssets, s1) ← totalAssets vaultCtx state
  if curAssets < 0 then throw mathOverflow
  let effAssets := effectiveAssets curAssets
  if !(FitsI128 effAssets) then throw mathOverflow
  let offset ← getDecimalsOffset vaultCtx s1
  if MAX_DECIMALS_OFFSET < offset then throw mathOverflow
  let supply ← FungibleToken.totalSupply vaultCtx s1
  if supply < 0 then throw mathOverflow
  let effSupply := effectiveSupply supply offset.toNat
  if !(FitsI128 effSupply) then throw mathOverflow
  let assets :=
    if roundUp then previewMint curAssets supply offset.toNat shares
    else previewRedeem curAssets supply offset.toNat shares
  if !(FitsI128 assets) then throw mathOverflow
  return (assets, s1)

def previewDepositState (vaultCtx : LedgerState.Context) (state : LedgerState.State)
    (assets : Int) : Except HostError (Int × LedgerState.State) :=
  checkedConvertToShares vaultCtx state assets false

def previewWithdrawState (vaultCtx : LedgerState.Context) (state : LedgerState.State)
    (assets : Int) : Except HostError (Int × LedgerState.State) :=
  checkedConvertToShares vaultCtx state assets true

def previewMintState (vaultCtx : LedgerState.Context) (state : LedgerState.State)
    (shares : Int) : Except HostError (Int × LedgerState.State) :=
  checkedConvertToAssets vaultCtx state shares true

def previewRedeemState (vaultCtx : LedgerState.Context) (state : LedgerState.State)
    (shares : Int) : Except HostError (Int × LedgerState.State) :=
  checkedConvertToAssets vaultCtx state shares false

def maxMintUnderSupplyBoundState (vaultCtx : LedgerState.Context) (state : LedgerState.State) :
    Except HostError Int := do
  let offset ← getDecimalsOffset vaultCtx state
  if MAX_DECIMALS_OFFSET < offset then return 0
  let supply ← FungibleToken.totalSupply vaultCtx state
  return maxMintUnderSupplyBound supply offset.toNat

def maxMintState (vaultCtx : LedgerState.Context) (state : LedgerState.State) :
    Except HostError (Int × LedgerState.State) := do
  let supplyLimit ← maxMintUnderSupplyBoundState vaultCtx state
  if supplyLimit ≤ 0 then return (0, state)
  let (curAssets, s1) ← totalAssets vaultCtx state
  if curAssets < 0 ∨ !(FitsI128 (curAssets + 1)) then return (0, s1)
  let effSupply := maxI128 - supplyLimit
  let payable := min maxI128 (mulDivFloorNonneg maxI128 effSupply (curAssets + 1))
  return (min supplyLimit payable, s1)

def maxAssetsForSharesState (vaultCtx : LedgerState.Context) (state : LedgerState.State)
    (shares : Int) : Except HostError (Int × LedgerState.State) := do
  if shares ≤ 0 then return (0, state)
  let (curAssets, s1) ← totalAssets vaultCtx state
  if curAssets < 0 ∨ !(FitsI128 (curAssets + 1)) then return (0, s1)
  let offset ← getDecimalsOffset vaultCtx s1
  if MAX_DECIMALS_OFFSET < offset then return (0, s1)
  let supply ← FungibleToken.totalSupply vaultCtx s1
  if supply < 0 ∨ !(FitsI128 (effectiveSupply supply offset.toNat)) then return (0, s1)
  let converted := mulDivFloorNonneg shares (curAssets + 1) (effectiveSupply supply offset.toNat)
  return (min maxI128 converted, s1)

def maxDepositState (vaultCtx : LedgerState.Context) (state : LedgerState.State) :
    Except HostError (Int × LedgerState.State) := do
  let (mShares, s1) ← maxMintState vaultCtx state
  maxAssetsForSharesState vaultCtx s1 mShares

def maxWithdrawState (vaultCtx : LedgerState.Context) (state : LedgerState.State)
    (owner : StellarAsset.Address) : Except HostError (Int × LedgerState.State) := do
  let ownerShares ← FungibleToken.balance vaultCtx state owner
  previewRedeemState vaultCtx state ownerShares

def maxRedeemState (vaultCtx : LedgerState.Context) (state : LedgerState.State)
    (owner : StellarAsset.Address) : Except HostError (Int × LedgerState.State) := do
  let ownerShares ← FungibleToken.balance vaultCtx state owner
  let (worth, s1) ← previewRedeemState vaultCtx state ownerShares
  if worth = 0 then return (0, s1)
  return (ownerShares, s1)

def decimals (vaultCtx : LedgerState.Context) (state : LedgerState.State) :
    Except HostError UInt32 := do
  let _ ← querySacId vaultCtx state
  let offset ← getDecimalsOffset vaultCtx state
  if 2 ^ 32 ≤ (7 : Nat) + offset.toNat then throw mathOverflow
  return UInt32.ofNat (7 + offset.toNat)

def emitDeposit (vaultCtx : LedgerState.Context) (state : LedgerState.State)
    (operator fromAddr receiver : StellarAsset.Address) (assets shares : Int) :
    LedgerState.State :=
  let events := SDK.Events.publish state.events vaultCtx.contractId
    [.symbol "deposit".toUTF8, operator.value, fromAddr.value, receiver.value]
    (.vector [encodeI128 assets, encodeI128 shares])
  { state with events }

def emitWithdraw (vaultCtx : LedgerState.Context) (state : LedgerState.State)
    (operator receiver owner : StellarAsset.Address) (assets shares : Int) :
    LedgerState.State :=
  let events := SDK.Events.publish state.events vaultCtx.contractId
    [.symbol "withdraw".toUTF8, operator.value, receiver.value, owner.value]
    (.vector [encodeI128 assets, encodeI128 shares])
  { state with events }

/-- OpenZeppelin `Vault::deposit_internal`: enforces `total_supply + shares + 10^offset ≤ i128::MAX`,
transfers `assets` from `fromAddr` to the vault on the underlying SAC (`transfer` if
`operator = fromAddr`, else `transfer_from`), increments `TotalSupply`, and credits `receiver`. -/
def depositInternal (vaultCtx : LedgerState.Context) (state : LedgerState.State)
    (receiver : StellarAsset.Address) (assets shares : Int)
    (fromAddr operator : StellarAsset.Address) : Except HostError LedgerState.State := do
  if assets < 0 then throw vaultInvalidAssetsAmount
  if shares < 0 then throw vaultInvalidSharesAmount
  let offset ← getDecimalsOffset vaultCtx state
  if MAX_DECIMALS_OFFSET < offset then throw mathOverflow
  let supply ← FungibleToken.totalSupply vaultCtx state
  if supply < 0 then throw mathOverflow
  if !(FitsI128 (supply + shares)) then throw mathOverflow
  if !(FitsI128 (supply + shares + virtualShares offset.toNat)) then throw mathOverflow
  let sacId ← querySacId vaultCtx state
  let s1 ← sacTransferIn vaultCtx state sacId fromAddr operator assets
  let s2 ← FungibleToken.increaseTotalSupply vaultCtx s1 shares
  FungibleToken.updateBalances vaultCtx s2 none (some receiver) shares

/-- OpenZeppelin `Vault::withdraw_internal`: spends share allowance if `operator ≠ owner`,
debits `owner` shares, decrements `TotalSupply`, and transfers `assets` from the vault to
`receiver` on the underlying SAC. -/
def withdrawInternal (vaultCtx : LedgerState.Context) (state : LedgerState.State)
    (receiver owner : StellarAsset.Address) (assets shares : Int)
    (operator : StellarAsset.Address) : Except HostError LedgerState.State := do
  if assets < 0 then throw vaultInvalidAssetsAmount
  if shares < 0 then throw vaultInvalidSharesAmount
  let s1 ←
    if operator != owner then
      FungibleToken.spendAllowance vaultCtx state owner operator shares
    else
      pure state
  let s2 ← FungibleToken.updateBalances vaultCtx s1 (some owner) none shares
  let s3 ← FungibleToken.decreaseTotalSupply vaultCtx s2 shares
  let sacId ← querySacId vaultCtx s3
  sacTransferOut vaultCtx s3 sacId receiver assets

def deposit (vaultCtx : LedgerState.Context) (state : LedgerState.State) (assets : Int)
    (receiver fromAddr operator : StellarAsset.Address) :
    Except HostError (Int × LedgerState.State) := do
  let sAuth ← LedgerState.authorizeAddress vaultCtx state operator.toStrKey
  let (shares, sPrev) ← previewDepositState vaultCtx sAuth assets
  let maxSupplyBound ← maxMintUnderSupplyBoundState vaultCtx sPrev
  if maxSupplyBound < shares then throw vaultExceededMaxDeposit
  if shares = 0 ∧ 0 < assets then throw vaultZeroShares
  let sDep ← depositInternal vaultCtx sPrev receiver assets shares fromAddr operator
  return (shares, emitDeposit vaultCtx sDep operator fromAddr receiver assets shares)

def mint (vaultCtx : LedgerState.Context) (state : LedgerState.State) (shares : Int)
    (receiver fromAddr operator : StellarAsset.Address) :
    Except HostError (Int × LedgerState.State) := do
  let sAuth ← LedgerState.authorizeAddress vaultCtx state operator.toStrKey
  if shares < 0 then throw vaultInvalidSharesAmount
  let (maxShares, sMax) ← maxMintState vaultCtx sAuth
  if maxShares < shares then throw vaultExceededMaxMint
  let (assets, sPrev) ← previewMintState vaultCtx sMax shares
  let sDep ← depositInternal vaultCtx sPrev receiver assets shares fromAddr operator
  return (assets, emitDeposit vaultCtx sDep operator fromAddr receiver assets shares)

def withdraw (vaultCtx : LedgerState.Context) (state : LedgerState.State) (assets : Int)
    (receiver owner operator : StellarAsset.Address) :
    Except HostError (Int × LedgerState.State) := do
  let sAuth ← LedgerState.authorizeAddress vaultCtx state operator.toStrKey
  if assets < 0 then throw vaultInvalidAssetsAmount
  let (maxAssets, sMax) ← maxWithdrawState vaultCtx sAuth owner
  if maxAssets < assets then throw vaultExceededMaxWithdraw
  let (shares, sPrev) ← previewWithdrawState vaultCtx sMax assets
  let sWdr ← withdrawInternal vaultCtx sPrev receiver owner assets shares operator
  return (shares, emitWithdraw vaultCtx sWdr operator receiver owner assets shares)

def redeem (vaultCtx : LedgerState.Context) (state : LedgerState.State) (shares : Int)
    (receiver owner operator : StellarAsset.Address) :
    Except HostError (Int × LedgerState.State) := do
  let sAuth ← LedgerState.authorizeAddress vaultCtx state operator.toStrKey
  if shares < 0 then throw vaultInvalidSharesAmount
  let (maxShares, sMax) ← maxRedeemState vaultCtx sAuth owner
  if maxShares < shares then throw vaultExceededMaxRedeem
  let (assets, sPrev) ← previewRedeemState vaultCtx sMax shares
  if assets = 0 ∧ 0 < shares then throw vaultZeroAssets
  let sWdr ← withdrawInternal vaultCtx sPrev receiver owner assets shares operator
  return (assets, emitWithdraw vaultCtx sWdr operator receiver owner assets shares)

/-! ### `CappedVault` (`Compose<(Vault, Capped, TotalSupply)>`) -/

def cappedMaxMintState (vaultCtx : LedgerState.Context) (state : LedgerState.State) :
    Except HostError (Int × LedgerState.State) := do
  let cap ← FungibleToken.queryCap vaultCtx state
  let supply ← FungibleToken.totalSupply vaultCtx state
  let remaining := max 0 (cap - supply)
  let (vMax, s1) ← maxMintState vaultCtx state
  return (min remaining vMax, s1)

def cappedMaxDepositState (vaultCtx : LedgerState.Context) (state : LedgerState.State) :
    Except HostError (Int × LedgerState.State) := do
  let (mShares, s1) ← cappedMaxMintState vaultCtx state
  maxAssetsForSharesState vaultCtx s1 mShares

def cappedDeposit (vaultCtx : LedgerState.Context) (state : LedgerState.State) (assets : Int)
    (receiver fromAddr operator : StellarAsset.Address) :
    Except HostError (Int × LedgerState.State) := do
  let (previewShares, sPrev) ← previewDepositState vaultCtx state assets
  let supply ← FungibleToken.totalSupply vaultCtx sPrev
  FungibleToken.checkCap vaultCtx sPrev previewShares supply
  deposit vaultCtx sPrev assets receiver fromAddr operator

def cappedMint (vaultCtx : LedgerState.Context) (state : LedgerState.State) (shares : Int)
    (receiver fromAddr operator : StellarAsset.Address) :
    Except HostError (Int × LedgerState.State) := do
  if shares < 0 then throw vaultInvalidSharesAmount
  let supply ← FungibleToken.totalSupply vaultCtx state
  FungibleToken.checkCap vaultCtx state shares supply
  mint vaultCtx state shares receiver fromAddr operator

/-! ## Cross-Contract Frame & Slot Isolation Lemmas -/

private theorem sacAllowance_spend_preserves_other_slot {ctx : LedgerState.StorageContext}
    {time : Host.Storage.LedgerTime} {store next : LedgerState.Store}
    {owner spender : RuntimeVal} {amount : Int}
    (ok : SacAllowance.spend ctx time store owner spender amount = .ok next)
    (slot : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (neSlot : slot ≠ ctx.slot .temporary (SacAllowance.key owner spender)) :
    next slot = store slot := by
  unfold SacAllowance.spend at ok
  obtain ⟨existing, hRead, ok⟩ := successfulBind ok
  by_cases hAllow : SacAllowance.available time existing < amount
  · simp [hAllow, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hAllow, ↓reduceIte, Pure.pure, Except.pure] at ok
    by_cases hPos : 0 < amount
    · simp only [hPos, ↓reduceIte] at ok
      cases existing with
      | none => simp [throw, throwThe, MonadExceptOf.throw] at ok
      | some val =>
        dsimp only at ok
        by_cases hFits : SacContractBalance.Fits
            (SacAllowance.available time (some val) - amount)
        · simp only [hFits, ↓reduceIte] at ok
          exact (SacAllowance.write_effect ctx time store next owner spender _ val.liveUntil
            (some val) hRead (by simp) ok).2.2.2 slot neSlot
        · simp [hFits, throw, throwThe, MonadExceptOf.throw] at ok
    · simp only [hPos, ↓reduceIte, Except.ok.injEq] at ok
      subst next; rfl

private theorem spend_account_elim {ctx : LedgerState.Context} {s1 s2 : LedgerState.State}
    {id : BitVec 256} {q : Int}
    (h : StellarAsset.spend ctx s1 (.account id) q = .ok s2) :
    ∃ asset cl,
      SacMetadata.asset ctx.storage s1.store = .ok asset ∧
      SacClassic.applyDelta (StellarAsset.classicContext ctx) asset s1.classic id (-q) = .ok cl ∧
      s2 = { s1 with classic := cl } := by
  obtain ⟨asset, hA, h⟩ := SacContractBalance.successfulBind h
  obtain ⟨auth, _, h⟩ := SacContractBalance.successfulBind h
  cases auth <;> simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  change (do
    if q > SacClassic.maxI64 then throw SacClassic.amountOverflow
    let classic ← SacClassic.applyDelta (StellarAsset.classicContext ctx) asset s1.classic id (-q)
    return { s1 with classic }) = .ok s2 at h
  by_cases hOv : q > SacClassic.maxI64
  · simp [hOv, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [hOv, ↓reduceIte] at h
    obtain ⟨cl, hCl, hDone⟩ := SacContractBalance.successfulBind
      (show (SacClassic.applyDelta (StellarAsset.classicContext ctx) asset s1.classic id (-q) >>=
        fun classic => pure { s1 with classic }) = .ok s2 by
        simpa [Bind.bind, Except.bind, Pure.pure, Except.pure] using h)
    cases hDone
    exact ⟨asset, cl, hA, hCl, rfl⟩

private theorem receive_account_elim {ctx : LedgerState.Context} {s1 s2 : LedgerState.State}
    {id : BitVec 256} {q : Int}
    (h : StellarAsset.receive ctx s1 (.account id) q = .ok s2) :
    ∃ asset cl,
      SacMetadata.asset ctx.storage s1.store = .ok asset ∧
      SacClassic.applyDelta (StellarAsset.classicContext ctx) asset s1.classic id q = .ok cl ∧
      s2 = { s1 with classic := cl } := by
  obtain ⟨asset, hA, h⟩ := SacContractBalance.successfulBind h
  obtain ⟨auth, _, h⟩ := SacContractBalance.successfulBind h
  cases auth <;> simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  change (do
    if q > SacClassic.maxI64 then throw SacClassic.amountOverflow
    let classic ← SacClassic.applyDelta (StellarAsset.classicContext ctx) asset s1.classic id q
    return { s1 with classic }) = .ok s2 at h
  by_cases hOv : q > SacClassic.maxI64
  · simp [hOv, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  · simp only [hOv, ↓reduceIte] at h
    obtain ⟨cl, hCl, hDone⟩ := SacContractBalance.successfulBind
      (show (SacClassic.applyDelta (StellarAsset.classicContext ctx) asset s1.classic id q >>=
        fun classic => pure { s1 with classic }) = .ok s2 by
        simpa [Bind.bind, Except.bind, Pure.pure, Except.pure] using h)
    cases hDone
    exact ⟨asset, cl, hA, hCl, rfl⟩

private theorem applyDelta_debit_sacClassicBalOf {cCtx : SacClassic.Context}
    {asset : ContractId.Asset} {cl cl' : SacClassic.State} {id : BitVec 256} {q : Int}
    (hq : 0 ≤ q) (notIssuer : SacClassic.isIssuer asset id = false)
    (ok : SacClassic.applyDelta cCtx asset cl id (-q) = .ok cl') :
    sacClassicBalOf asset cl' id = sacClassicBalOf asset cl id - q := by
  unfold SacClassic.applyDelta at ok
  by_cases hFits : SacClassic.fitsI64 (-q)
  · simp only [hFits, ↓reduceIte] at ok
    cases hIss : SacClassic.issuer asset with
    | none =>
      simp only [hIss] at ok
      obtain ⟨accOpt, hFind, ok⟩ := SacContractBalance.successfulBind ok
      unfold SacClassic.findAccount at hFind
      obtain ⟨_, _, hFindEq⟩ := SacContractBalance.successfulBind hFind
      cases hFindEq
      cases hAcc : cl.accounts id with
      | none =>
        rw [hAcc] at ok
        obtain ⟨newAcc, hNew, _⟩ := SacContractBalance.successfulBind ok
        unfold SacClassic.newAccount at hNew
        have hLe0 : -q ≤ 0 := by omega
        simp [hLe0, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hNew
      | some entry =>
        rw [hAcc] at ok
        obtain ⟨bounds, _, ok⟩ := SacContractBalance.successfulBind ok
        obtain ⟨nextBal, hChanged, ok⟩ := SacContractBalance.successfulBind ok
        unfold SacClassic.changedBalance at hChanged
        dsimp only at hChanged
        split at hChanged <;> simp at hChanged
        subst nextBal
        obtain ⟨_, _, hWrite⟩ := SacContractBalance.successfulBind
          (show (SacClassic.enforce cCtx (.account id) .readWrite >>=
            fun _ => pure (cl.putAccount id { entry with balance := entry.balance + -q })) = .ok cl'
            from ok)
        cases hWrite
        simp [sacClassicBalOf, hIss, hAcc, SacClassic.State.putAccount]
        omega
    | some issuerId =>
      have hNeIss : ¬(issuerId = id) := by
        intro hEq; subst hEq
        simp [SacClassic.isIssuer, hIss] at notIssuer
      simp only [hIss, hNeIss, ↓reduceIte] at ok
      obtain ⟨entry, hTl, ok⟩ := SacContractBalance.successfulBind ok
      unfold SacClassic.readTrustline at hTl
      obtain ⟨_, _, hTl⟩ := SacContractBalance.successfulBind hTl
      cases hTlOpt : cl.trustlines asset id with
      | none => rw [hTlOpt] at hTl; simp [throw, throwThe, MonadExceptOf.throw] at hTl
      | some tlEntry =>
        rw [hTlOpt] at hTl
        simp only [Pure.pure, Except.pure, Except.ok.injEq] at hTl
        subst entry
        obtain ⟨bounds, _, ok⟩ := SacContractBalance.successfulBind ok
        obtain ⟨nextBal, hChanged, ok⟩ := SacContractBalance.successfulBind ok
        unfold SacClassic.changedBalance at hChanged
        dsimp only at hChanged
        split at hChanged <;> simp at hChanged
        subst nextBal
        obtain ⟨_, _, hWrite⟩ := SacContractBalance.successfulBind
          (show (SacClassic.enforce cCtx (.trustline asset id) .readWrite >>=
            fun _ => pure (cl.putTrustline asset id { tlEntry with balance := tlEntry.balance + -q })) = .ok cl'
            from ok)
        cases hWrite
        simp [sacClassicBalOf, hIss, hNeIss, hTlOpt, SacClassic.State.putTrustline]
        omega
  · simp [hFits, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok

private theorem sac_transferFrom_preserves_other_contract_non_nonce_slots
    {sacCtx : LedgerState.Context} {before after : LedgerState.State}
    {spender owner destination : StellarAsset.Address} {quantity : Int}
    (ok : StellarAsset.transferFrom sacCtx before spender owner destination quantity = .ok after)
    (slot : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (otherContract : slot.contract ≠ sacCtx.contractId)
    (nonNonce : ∀ key, slot ≠ LedgerState.nonceSlot key) :
    after.store slot = before.store slot := by
  obtain ⟨_, checked, live, allowStore, spent, received, _,
    hAuth, hExt, hAllow, hSpend, hRecv, _, rfl⟩ := StellarAsset.transferFrom_ok_elim ok
  have h1 : checked.store slot = before.store slot :=
    StellarAsset.authorize_preserves_non_nonce_slots hAuth slot nonNonce
  have h2 : live.store slot = checked.store slot :=
    congrFun (StellarAsset.extend_preserves_fields hExt).1 slot
  have h3 : allowStore slot = live.store slot :=
    sacAllowance_spend_preserves_other_slot hAllow slot
      (fun hEq => otherContract (congrArg Host.Storage.Slot.contract hEq))
  have h4 : spent.store slot = allowStore slot := by
    cases owner with
    | account id =>
      obtain ⟨_, _, _, _, rfl⟩ := spend_account_elim hSpend
      rfl
    | contract id =>
      obtain ⟨st, hSp, rfl⟩ := SacContractBalance.map_eq_ok hSpend
      exact SacContractBalance.spend_preserves_other_slot _ _ _ _ _ _ _ hSp slot
        (fun hEq => otherContract (congrArg Host.Storage.Slot.contract hEq))
  have h5 : received.store slot = spent.store slot := by
    cases destination with
    | account id =>
      obtain ⟨_, _, _, _, rfl⟩ := receive_account_elim hRecv
      rfl
    | contract id =>
      obtain ⟨st, hRc, rfl⟩ := SacContractBalance.map_eq_ok hRecv
      exact SacContractBalance.receive_preserves_other_slot _ _ _ _ _ _ _ _ hRc slot
        (fun hEq => otherContract (congrArg Host.Storage.Slot.contract hEq))
  exact h5.trans (h4.trans (h3.trans (h2.trans h1)))

private theorem totalAssets_ok_spec {vaultCtx : LedgerState.Context}
    {state next : LedgerState.State} {curAssets : Int}
    (ok : totalAssets vaultCtx state = .ok (curAssets, next)) :
    ∃ sacId,
      assetOf vaultCtx.contractId state.store = some (.contract sacId) ∧
      sacId ≠ vaultCtx.contractId ∧
      curAssets = sacContractBalOf sacId state.store vaultCtx.contractId ∧
      next.classic = state.classic ∧
      (∀ slot, slot.contract = vaultCtx.contractId → next.store slot = state.store slot) ∧
      (∀ slot, Host.Storage.valueAt next.store slot = Host.Storage.valueAt state.store slot) := by
  unfold totalAssets callSac at ok
  obtain ⟨sacId, hQSac, ok⟩ := successfulBind ok
  have hAssetOf : assetOf vaultCtx.contractId state.store = some (.contract sacId) := by
    unfold querySacId at hQSac
    obtain ⟨a, hQA, hQEq⟩ := successfulBind hQSac
    have hAOf := queryAsset_ok_eq_assetOf hQA
    cases a with
    | account _ => simp [throw, throwThe, MonadExceptOf.throw] at hQEq
    | contract cid =>
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hQEq
      subst cid; exact hAOf
  by_cases hSelf : sacId = vaultCtx.contractId
  · simp [hSelf, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hSelf, ↓reduceIte] at ok
    obtain ⟨_, _, ok⟩ := successfulBind ok
    obtain ⟨⟨val, child⟩, hBal, hDone⟩ := successfulBind ok
    cases hDone
    obtain ⟨live, hExt, hRaw, _⟩ := StellarAsset.balance_extends_ttl hBal
    have hLiveStoreEq : live.store = state.store := (StellarAsset.extend_preserves_fields hExt).1
    have hVaultPres : ∀ slot, slot.contract = vaultCtx.contractId →
        child.store slot = state.store slot := by
      intro slot hVSlot
      have hOutside : ∀ owner,
          slot ≠ (sacContext vaultCtx sacId).storage.slot .persistent
            (SacContractBalance.key owner) := by
        intro owner hEq
        have hCon := congrArg Host.Storage.Slot.contract hEq
        rw [hVSlot] at hCon; exact hSelf hCon.symm
      exact (StellarAsset.rawBalance_preserves_other_slots hRaw slot hOutside).trans
        (congrFun hLiveStoreEq slot)
    unfold StellarAsset.rawBalance at hRaw
    obtain ⟨⟨bv, balStore⟩, hSBal, hMapEq⟩ := SacContractBalance.map_eq_ok hRaw
    have hBvEq : bv = val := (Prod.mk.inj hMapEq).1
    subst hBvEq
    have hChildStore : child.store = balStore := (Prod.mk.inj hMapEq).2 ▸ rfl
    have hChildClassic : child.classic = state.classic := by
      have hc1 : child.classic = live.classic := (Prod.mk.inj hMapEq).2 ▸ rfl
      exact hc1.trans (StellarAsset.extend_preserves_fields hExt).2.2
    unfold SacContractBalance.balance at hSBal
    obtain ⟨rawOpt, hRR, hSBal⟩ := successfulBind hSBal
    unfold SacContractBalance.readRaw SacContractBalance.readLedgerSlot at hRR
    obtain ⟨_, _, hRRP⟩ := successfulBind hRR
    cases hRRP
    let bSlot := (sacContext vaultCtx sacId).storage.slot .persistent
      (SacContractBalance.key vaultCtx.contractId)
    have hbSlotEq :
        (⟨sacId, .persistent, SacContractBalance.key vaultCtx.contractId⟩ :
          Host.Storage.Slot Auth.ContractId RuntimeVal) = bSlot := rfl
    cases hVal : Host.Storage.valueAt live.store bSlot with
    | none =>
      rw [hVal] at hSBal
      cases hSBal
      have hBalZero : sacContractBalOf sacId state.store vaultCtx.contractId = 0 := by
        unfold sacContractBalOf
        rw [hbSlotEq, ← hLiveStoreEq, hVal]
      refine ⟨sacId, hAssetOf, hSelf, hBalZero.symm, hChildClassic, hVaultPres, ?_⟩
      intro slot
      dsimp only [LedgerState.popAuthFrame]
      rw [hChildStore, hLiveStoreEq]
    | some raw =>
      rw [hVal] at hSBal
      obtain ⟨extStore, hExtB, hSBal⟩ := successfulBind hSBal
      obtain ⟨decVal, hDec, hSBal⟩ := successfulBind hSBal
      cases hSBal
      have hBalAmt : sacContractBalOf sacId state.store vaultCtx.contractId = decVal.amount := by
        unfold sacContractBalOf
        rw [hbSlotEq, ← hLiveStoreEq, hVal]
        simp [hDec]
      have hValPres : ∀ slot,
          Host.Storage.valueAt balStore slot = Host.Storage.valueAt state.store slot := by
        intro slot
        by_cases hEqB : slot = bSlot
        · rw [hEqB]
          have hAtB := (SacContractBalance.extend_effect _ _ _ _ _ hExtB).1
          rw [hAtB, hLiveStoreEq]
        · have hOther := Host.Storage.extend_contract_data_ttl_other_slot _ _ _ _ _ _ _ _
            (SacContractBalance.mapError_eq_ok hExtB) slot hEqB
          simp [Host.Storage.valueAt, hOther, hLiveStoreEq]
      refine ⟨sacId, hAssetOf, hSelf, hBalAmt.symm, hChildClassic, hVaultPres, ?_⟩
      intro slot
      dsimp only [LedgerState.popAuthFrame]
      rw [hChildStore, hValPres slot]

private theorem totalAssets_preserves_vault_slots {vaultCtx : LedgerState.Context}
    {state next : LedgerState.State} {curAssets : Int}
    (ok : totalAssets vaultCtx state = .ok (curAssets, next))
    (slot : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (vaultSlot : slot.contract = vaultCtx.contractId) :
    next.store slot = state.store slot ∧ next.classic = state.classic := by
  obtain ⟨_, _, _, _, hCl, hVPres, _⟩ := totalAssets_ok_spec ok
  exact ⟨hVPres slot vaultSlot, hCl⟩

private theorem checkedConvertToShares_preserves_vault_slots {vaultCtx : LedgerState.Context}
    {state next : LedgerState.State} {assets shares : Int} {roundUp : Bool}
    (ok : checkedConvertToShares vaultCtx state assets roundUp = .ok (shares, next))
    (slot : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (vaultSlot : slot.contract = vaultCtx.contractId) :
    next.store slot = state.store slot ∧ next.classic = state.classic := by
  unfold checkedConvertToShares at ok
  by_cases hNeg : assets < 0
  · simp [hNeg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hNeg, ↓reduceIte] at ok
    by_cases hZero : assets = 0
    · simp [hZero, Pure.pure, Except.pure] at ok
      obtain ⟨_, rfl⟩ := ok
      exact ⟨rfl, rfl⟩
    · simp only [hZero, ↓reduceIte] at ok
      obtain ⟨off, _, ok⟩ := successfulBind ok
      by_cases hOff : MAX_DECIMALS_OFFSET < off
      · simp [hOff, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
      · simp only [hOff, ↓reduceIte] at ok
        obtain ⟨sup, _, ok⟩ := successfulBind ok
        by_cases hSup : sup < 0
        · simp [hSup, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
        · simp only [hSup, ↓reduceIte] at ok
          by_cases hES : !(FitsI128 (effectiveSupply sup off.toNat))
          · simp [hES, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
          · simp only [hES, Bool.false_eq_true, ↓reduceIte] at ok
            obtain ⟨⟨curA, s1⟩, hTA, ok⟩ := successfulBind ok
            by_cases hCA : curA < 0
            · simp [hCA, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
            · simp only [hCA, ↓reduceIte] at ok
              by_cases hEA : !(FitsI128 (effectiveAssets curA))
              · simp [hEA, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
              · simp only [hEA, Bool.false_eq_true, ↓reduceIte] at ok
                cases roundUp <;> simp only [↓reduceIte, Bool.false_eq_true] at ok <;>
                  (split at ok
                   · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
                   · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
                     obtain ⟨_, rfl⟩ := ok
                     exact totalAssets_preserves_vault_slots hTA slot vaultSlot)

private theorem previewDepositState_ok_spec {vaultCtx : LedgerState.Context}
    {state next : LedgerState.State} {assets shares : Int}
    (ok : previewDepositState vaultCtx state assets = .ok (shares, next)) :
    0 ≤ assets ∧
    next.classic = state.classic ∧
    (∀ slot, slot.contract = vaultCtx.contractId → next.store slot = state.store slot) ∧
    (∀ slot, Host.Storage.valueAt next.store slot = Host.Storage.valueAt state.store slot) ∧
    (∀ sacId, assetOf vaultCtx.contractId state.store = some (.contract sacId) →
      shares = previewDeposit
        (sacContractBalOf sacId state.store vaultCtx.contractId)
        (FungibleToken.supplyOf vaultCtx.contractId state.store)
        (decimalsOffsetOf vaultCtx.contractId state.store).toNat
        assets) := by
  unfold previewDepositState checkedConvertToShares at ok
  by_cases hNeg : assets < 0
  · simp [hNeg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hNeg, ↓reduceIte] at ok
    by_cases hZero : assets = 0
    · simp [hZero, Pure.pure, Except.pure] at ok
      obtain ⟨hSh, rfl⟩ := ok
      refine ⟨by omega, rfl, fun _ _ => rfl, fun _ => rfl, fun _ _ => ?_⟩
      subst hZero; subst hSh; simp [previewDeposit]
    · simp only [hZero, ↓reduceIte] at ok
      obtain ⟨off, hOffR, ok⟩ := successfulBind ok
      have hOffEq := getDecimalsOffset_ok_eq_decimalsOffsetOf hOffR
      by_cases hOff : MAX_DECIMALS_OFFSET < off
      · simp [hOff, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
      · simp only [hOff, ↓reduceIte] at ok
        obtain ⟨sup, hSupR, ok⟩ := successfulBind ok
        have hSupEq := FungibleToken.totalSupply_ok_eq_supplyOf hSupR
        by_cases hSup : sup < 0
        · simp [hSup, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
        · simp only [hSup, ↓reduceIte] at ok
          by_cases hES : !(FitsI128 (effectiveSupply sup off.toNat))
          · simp [hES, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
          · simp only [hES, Bool.false_eq_true, ↓reduceIte] at ok
            obtain ⟨⟨curA, s1⟩, hTA, ok⟩ := successfulBind ok
            obtain ⟨sacId0, hAOf0, _, hCurAEq, hCl, hVPres, hValPres⟩ := totalAssets_ok_spec hTA
            by_cases hCA : curA < 0
            · simp [hCA, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
            · simp only [hCA, ↓reduceIte] at ok
              by_cases hEA : !(FitsI128 (effectiveAssets curA))
              · simp [hEA, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
              · simp only [hEA, Bool.false_eq_true, ↓reduceIte] at ok
                split at ok
                · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
                · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
                  obtain ⟨hShEq, rfl⟩ := ok
                  refine ⟨Int.not_lt.mp hNeg, hCl, hVPres, hValPres, fun sacId hAOf => ?_⟩
                  have hSameSac : sacId = sacId0 := by
                    rw [hAOf0] at hAOf; cases hAOf; rfl
                  subst hSameSac
                  rw [← hShEq, hCurAEq, hSupEq, hOffEq]

private theorem checkedConvertToAssets_preserves_vault_slots {vaultCtx : LedgerState.Context}
    {state next : LedgerState.State} {shares assets : Int} {roundUp : Bool}
    (ok : checkedConvertToAssets vaultCtx state shares roundUp = .ok (assets, next))
    (slot : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (vaultSlot : slot.contract = vaultCtx.contractId) :
    next.store slot = state.store slot ∧ next.classic = state.classic := by
  unfold checkedConvertToAssets at ok
  by_cases hNeg : shares < 0
  · simp [hNeg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hNeg, ↓reduceIte] at ok
    by_cases hZero : shares = 0
    · simp [hZero, Pure.pure, Except.pure] at ok
      obtain ⟨_, rfl⟩ := ok
      exact ⟨rfl, rfl⟩
    · simp only [hZero, ↓reduceIte] at ok
      obtain ⟨⟨curA, s1⟩, hTA, ok⟩ := successfulBind ok
      by_cases hCA : curA < 0
      · simp [hCA, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
      · simp only [hCA, ↓reduceIte] at ok
        by_cases hEA : !(FitsI128 (effectiveAssets curA))
        · simp [hEA, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
        · simp only [hEA, Bool.false_eq_true, ↓reduceIte] at ok
          obtain ⟨off, _, ok⟩ := successfulBind ok
          by_cases hOff : MAX_DECIMALS_OFFSET < off
          · simp [hOff, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
          · simp only [hOff, ↓reduceIte] at ok
            obtain ⟨sup, _, ok⟩ := successfulBind ok
            by_cases hSup : sup < 0
            · simp [hSup, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
            · simp only [hSup, ↓reduceIte] at ok
              by_cases hES : !(FitsI128 (effectiveSupply sup off.toNat))
              · simp [hES, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
              · simp only [hES, Bool.false_eq_true, ↓reduceIte] at ok
                cases roundUp <;> simp only [↓reduceIte, Bool.false_eq_true] at ok <;>
                  (split at ok
                   · simp [Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
                   · simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok
                     obtain ⟨_, rfl⟩ := ok
                     exact totalAssets_preserves_vault_slots hTA slot vaultSlot)

private theorem maxMintState_preserves_vault_slots {vaultCtx : LedgerState.Context}
    {state next : LedgerState.State} {maxShares : Int}
    (ok : maxMintState vaultCtx state = .ok (maxShares, next))
    (slot : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (vaultSlot : slot.contract = vaultCtx.contractId) :
    next.store slot = state.store slot ∧ next.classic = state.classic := by
  unfold maxMintState at ok
  obtain ⟨lim, _, ok⟩ := successfulBind ok
  by_cases hLe : lim ≤ 0
  · simp [hLe, Pure.pure, Except.pure] at ok
    obtain ⟨_, rfl⟩ := ok
    exact ⟨rfl, rfl⟩
  · simp only [hLe, ↓reduceIte, Bind.bind, Except.bind] at ok
    obtain ⟨⟨curA, s1⟩, hTA, ok⟩ := successfulBind ok
    split at ok <;> simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at ok <;>
      obtain ⟨_, rfl⟩ := ok <;>
      exact totalAssets_preserves_vault_slots hTA slot vaultSlot

private theorem sacTransferIn_preserves_vault_non_nonce_slots {vaultCtx : LedgerState.Context}
    {state next : LedgerState.State} {sacId : Auth.ContractId}
    {fromAddr operator : StellarAsset.Address} {assets : Int}
    (ok : sacTransferIn vaultCtx state sacId fromAddr operator assets = .ok next)
    (slot : Host.Storage.Slot Auth.ContractId RuntimeVal)
    (vaultSlot : slot.contract = vaultCtx.contractId)
    (nonNonce : ∀ key, slot ≠ LedgerState.nonceSlot key) :
    sacId ≠ vaultCtx.contractId ∧ next.store slot = state.store slot := by
  unfold sacTransferIn callSac at ok
  by_cases hOpEq : operator = fromAddr
  · simp only [hOpEq, ↓reduceIte] at ok
    obtain ⟨⟨_, next'⟩, hCall, hRet⟩ := successfulBind ok
    cases hRet
    by_cases hSelf : sacId = vaultCtx.contractId
    · simp [hSelf, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hCall
    · simp only [hSelf, ↓reduceIte] at hCall
      obtain ⟨_, _, hCall⟩ := successfulBind hCall
      obtain ⟨⟨_, child⟩, hMap, hDone⟩ := successfulBind hCall
      cases hDone
      obtain ⟨child', hTr, hMapEq⟩ := SacContractBalance.map_eq_ok hMap
      cases hMapEq
      have hOutside : ∀ owner,
          slot ≠ (sacContext vaultCtx sacId).storage.slot .persistent (SacContractBalance.key owner) := by
        intro owner hEq
        have hCon := congrArg Host.Storage.Slot.contract hEq
        rw [vaultSlot] at hCon
        exact hSelf hCon.symm
      exact ⟨hSelf, StellarAsset.transfer_preserves_non_nonce_slots hTr slot hOutside nonNonce⟩
  · simp only [hOpEq, ↓reduceIte] at ok
    obtain ⟨⟨_, next'⟩, hCall, hRet⟩ := successfulBind ok
    cases hRet
    by_cases hSelf : sacId = vaultCtx.contractId
    · simp [hSelf, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hCall
    · simp only [hSelf, ↓reduceIte] at hCall
      obtain ⟨_, _, hCall⟩ := successfulBind hCall
      obtain ⟨⟨_, child⟩, hMap, hDone⟩ := successfulBind hCall
      cases hDone
      obtain ⟨child', hTf, hMapEq⟩ := SacContractBalance.map_eq_ok hMap
      cases hMapEq
      have hOtherCon : slot.contract ≠ (sacContext vaultCtx sacId).contractId := by
        rw [vaultSlot]; exact Ne.symm hSelf
      exact ⟨hSelf, sac_transferFrom_preserves_other_contract_non_nonce_slots hTf slot hOtherCon nonNonce⟩

private theorem sacTransferIn_balance_conservation {vaultCtx : LedgerState.Context}
    {state next : LedgerState.State} {sacId : Auth.ContractId} {asset : ContractId.Asset}
    {fromAddr operator : StellarAsset.Address} {assets : Int}
    (ok : sacTransferIn vaultCtx state sacId fromAddr operator assets = .ok next)
    (hAsset : SacMetadata.asset (sacContext vaultCtx sacId).storage state.store = .ok asset)
    (notVaultSelf : fromAddr ≠ .contract vaultCtx.contractId)
    (notIssuer : ∀ aid, fromAddr = .account aid → SacClassic.isIssuer asset aid = false) :
    0 ≤ assets ∧
    sacId ≠ vaultCtx.contractId ∧
    sacBalOf sacId asset next fromAddr = sacBalOf sacId asset state fromAddr - assets ∧
    sacBalOf sacId asset next (.contract vaultCtx.contractId) =
      sacBalOf sacId asset state (.contract vaultCtx.contractId) + assets ∧
    sacBalOf sacId asset next fromAddr +
        sacBalOf sacId asset next (.contract vaultCtx.contractId) =
      sacBalOf sacId asset state fromAddr +
        sacBalOf sacId asset state (.contract vaultCtx.contractId) := by
  have hMove : ∀ (live spent received : LedgerState.State),
      0 ≤ assets →
      sacId ≠ vaultCtx.contractId →
      live.classic = state.classic →
      (∀ slot : Host.Storage.Slot Auth.ContractId RuntimeVal,
        slot.durability ≠ .temporary → live.store slot = state.store slot) →
      StellarAsset.spend (sacContext vaultCtx sacId) live fromAddr assets = .ok spent →
      StellarAsset.receive (sacContext vaultCtx sacId) spent
        (.contract vaultCtx.contractId) assets = .ok received →
      sacBalOf sacId asset received fromAddr = sacBalOf sacId asset state fromAddr - assets ∧
      sacBalOf sacId asset received (.contract vaultCtx.contractId) =
        sacBalOf sacId asset state (.contract vaultCtx.contractId) + assets := by
    intro live spent received hNonneg _ hClLive hStoreLive hSpend hRecv
    obtain ⟨recStore, hRecSt, hRecEq⟩ := SacContractBalance.map_eq_ok hRecv
    have hRecStore : received.store = recStore := hRecEq ▸ rfl
    have hRecCl : received.classic = spent.classic := hRecEq ▸ rfl
    obtain ⟨prevVaultOpt, postVaultVal, hReadVaultPrev, hReadVaultPost, _, hPostVaultAmt, hRecOther⟩ :=
      SacContractBalance.receive_bal_effect hRecSt
    have hVaultPostBal : sacContractBalOf sacId recStore vaultCtx.contractId = postVaultVal.amount := by
      have := sacContractBalOf_of_read hReadVaultPost
      simpa [sacContext] using this
    have hVaultSpentBal : sacContractBalOf sacId spent.store vaultCtx.contractId =
        prevVaultOpt.elim 0 (·.amount) := by
      have := sacContractBalOf_of_read hReadVaultPrev
      simpa [sacContext] using this
    have hLiveVaultEqState : sacContractBalOf sacId live.store vaultCtx.contractId =
        sacContractBalOf sacId state.store vaultCtx.contractId :=
      sacContractBalOf_congr (hStoreLive ⟨sacId, .persistent, SacContractBalance.key vaultCtx.contractId⟩
        (by intro h; cases h))
    cases fromAddr with
    | account aid =>
      obtain ⟨assetSp, clSp, hAssetSp, hDelta, hSpEq⟩ := spend_account_elim hSpend
      have hSpStore : spent.store = live.store := hSpEq ▸ rfl
      have hSpCl : spent.classic = clSp := hSpEq ▸ rfl
      have hAssetLive : SacMetadata.asset (sacContext vaultCtx sacId).storage live.store = .ok asset := by
        have hSlotEq := hStoreLive
          ((sacContext vaultCtx sacId).storage.slot .instance SacMetadata.assetKey)
          (by intro h; cases h)
        simpa [SacMetadata.asset, SacMetadata.read, Host.Storage.getContractData,
          Host.Storage.valueAt, hSlotEq] using hAsset
      have hSameAsset : assetSp = asset := Except.ok.inj (hAssetSp.symm.trans hAssetLive)
      subst assetSp
      have hDeb := applyDelta_debit_sacClassicBalOf hNonneg (notIssuer aid rfl) hDelta
      have hFromFinal : sacBalOf sacId asset received (.account aid) =
          sacBalOf sacId asset state (.account aid) - assets := by
        simp only [sacBalOf]
        rw [hRecCl, hSpCl, hDeb, hClLive]
      have hVaultFinal : sacBalOf sacId asset received (.contract vaultCtx.contractId) =
          sacBalOf sacId asset state (.contract vaultCtx.contractId) + assets := by
        simp only [sacBalOf]
        rw [hRecStore, hVaultPostBal, hPostVaultAmt, ← hVaultSpentBal, hSpStore, hLiveVaultEqState]
      exact ⟨hFromFinal, hVaultFinal⟩
    | contract senderCid =>
      have hSenderNeVault : senderCid ≠ vaultCtx.contractId := by
        intro hEq; exact notVaultSelf (congrArg StellarAsset.Address.contract hEq)
      obtain ⟨spStore, hSpSt, hSpEq⟩ := SacContractBalance.map_eq_ok hSpend
      have hSpStore : spent.store = spStore := hSpEq ▸ rfl
      obtain ⟨prevSendOpt, postSendOpt, hReadSendPrev, hReadSendPost, _, hPostSendAmt, hSpOther⟩ :=
        SacContractBalance.spend_bal_effect hNonneg hSpSt
      have hSendLiveBal : sacContractBalOf sacId live.store senderCid =
          prevSendOpt.elim 0 (·.amount) := by
        have := sacContractBalOf_of_read hReadSendPrev
        simpa [sacContext] using this
      have hSendSpentBal : sacContractBalOf sacId spStore senderCid =
          postSendOpt.elim 0 (·.amount) := by
        have := sacContractBalOf_of_read hReadSendPost
        simpa [sacContext] using this
      have hLiveSendEqState : sacContractBalOf sacId live.store senderCid =
          sacContractBalOf sacId state.store senderCid :=
        sacContractBalOf_congr (hStoreLive ⟨sacId, .persistent, SacContractBalance.key senderCid⟩
          (by intro h; cases h))
      have hSlotNe : (⟨sacId, .persistent, SacContractBalance.key senderCid⟩ :
          Host.Storage.Slot Auth.ContractId RuntimeVal) ≠
          (sacContext vaultCtx sacId).storage.slot .persistent
            (SacContractBalance.key vaultCtx.contractId) := by
        intro hEq
        have hK := SacContractBalance.key_injective (congrArg Host.Storage.Slot.key hEq)
        exact hSenderNeVault hK
      have hRecPreservesSender : sacContractBalOf sacId recStore senderCid =
          sacContractBalOf sacId spStore senderCid := by
        apply sacContractBalOf_congr
        rw [← hSpStore]
        exact hRecOther _ hSlotNe
      have hSpPreservesVault : sacContractBalOf sacId spStore vaultCtx.contractId =
          sacContractBalOf sacId live.store vaultCtx.contractId := by
        apply sacContractBalOf_congr
        exact hSpOther _ (fun hEq => hSenderNeVault
          (SacContractBalance.key_injective (congrArg Host.Storage.Slot.key hEq)).symm)
      have hFromFinal : sacBalOf sacId asset received (.contract senderCid) =
          sacBalOf sacId asset state (.contract senderCid) - assets := by
        simp only [sacBalOf]
        rw [hRecStore, hRecPreservesSender, hSendSpentBal, hPostSendAmt, ← hSendLiveBal, hLiveSendEqState]
      have hVaultFinal : sacBalOf sacId asset received (.contract vaultCtx.contractId) =
          sacBalOf sacId asset state (.contract vaultCtx.contractId) + assets := by
        simp only [sacBalOf]
        rw [hRecStore, hVaultPostBal, hPostVaultAmt, ← hVaultSpentBal, hSpStore, hSpPreservesVault,
          hLiveVaultEqState]
      exact ⟨hFromFinal, hVaultFinal⟩
  unfold sacTransferIn callSac at ok
  by_cases hOpEq : operator = fromAddr
  · simp only [hOpEq, ↓reduceIte] at ok
    obtain ⟨⟨_, next'⟩, hCall, hRet⟩ := successfulBind ok
    cases hRet
    by_cases hSelf : sacId = vaultCtx.contractId
    · simp [hSelf, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hCall
    · simp only [hSelf, ↓reduceIte] at hCall
      obtain ⟨_, _, hCall⟩ := successfulBind hCall
      obtain ⟨⟨_, child⟩, hMap, hDone⟩ := successfulBind hCall
      cases hDone
      obtain ⟨child', hTr, hMapEq⟩ := SacContractBalance.map_eq_ok hMap
      cases hMapEq
      obtain ⟨hNonneg, checked, live, spent, received, ev, hAuth, hExt, hSpend, hRecv, _, rfl⟩ :=
        StellarAsset.transfer_ok_elim hTr
      obtain ⟨hClAuth, hStoreAuth⟩ := LedgerState.authorizeAddressOpt_default_preserves hAuth
      have hClLive : live.classic = state.classic :=
        (StellarAsset.extend_preserves_fields hExt).2.2.trans hClAuth
      have hStoreLive : ∀ slot : Host.Storage.Slot Auth.ContractId RuntimeVal,
          slot.durability ≠ .temporary → live.store slot = state.store slot := by
        intro slot hDur
        rw [congrFun (StellarAsset.extend_preserves_fields hExt).1 slot]
        exact hStoreAuth slot (fun k hEq => hDur (by
          have hd := congrArg Host.Storage.Slot.durability hEq
          dsimp [LedgerState.nonceSlot, Host.Storage.Context.slot] at hd
          exact hd))
      obtain ⟨hF, hV⟩ := hMove live spent received hNonneg hSelf hClLive hStoreLive hSpend hRecv
      have hPopF : sacBalOf sacId asset (LedgerState.popAuthFrame { received with events := ev })
          fromAddr = sacBalOf sacId asset received fromAddr := by cases fromAddr <;> rfl
      have hPopV : sacBalOf sacId asset (LedgerState.popAuthFrame { received with events := ev })
          (.contract vaultCtx.contractId) = sacBalOf sacId asset received (.contract vaultCtx.contractId) := rfl
      dsimp only
      rw [hPopF, hPopV]
      exact ⟨hNonneg, hSelf, hF, hV, by omega⟩
  · simp only [hOpEq, ↓reduceIte] at ok
    obtain ⟨⟨_, next'⟩, hCall, hRet⟩ := successfulBind ok
    cases hRet
    by_cases hSelf : sacId = vaultCtx.contractId
    · simp [hSelf, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hCall
    · simp only [hSelf, ↓reduceIte] at hCall
      obtain ⟨_, _, hCall⟩ := successfulBind hCall
      obtain ⟨⟨_, child⟩, hMap, hDone⟩ := successfulBind hCall
      cases hDone
      obtain ⟨child', hTf, hMapEq⟩ := SacContractBalance.map_eq_ok hMap
      cases hMapEq
      obtain ⟨hNonneg, checked, live, allowStore, spent, received, ev,
        hAuth, hExt, hAllow, hSpend, hRecv, _, rfl⟩ :=
        StellarAsset.transferFrom_ok_elim hTf
      obtain ⟨hClAuth, hStoreAuth⟩ := LedgerState.authorizeAddressOpt_default_preserves hAuth
      have hClLive : ({ live with store := allowStore } : LedgerState.State).classic = state.classic :=
        (StellarAsset.extend_preserves_fields hExt).2.2.trans hClAuth
      have hStoreAllow : ∀ slot : Host.Storage.Slot Auth.ContractId RuntimeVal,
          slot.durability ≠ .temporary →
          ({ live with store := allowStore } : LedgerState.State).store slot = state.store slot := by
        intro slot hDur
        dsimp only
        have h1 : allowStore slot = live.store slot :=
          sacAllowance_spend_preserves_other_slot hAllow slot
            (fun hEq => hDur (congrArg Host.Storage.Slot.durability hEq))
        have h2 : live.store slot = checked.store slot :=
          congrFun (StellarAsset.extend_preserves_fields hExt).1 slot
        have h3 : checked.store slot = state.store slot :=
          hStoreAuth slot (fun k hEq => hDur (by
            have hd := congrArg Host.Storage.Slot.durability hEq
            dsimp [LedgerState.nonceSlot, Host.Storage.Context.slot] at hd
            exact hd))
        exact h1.trans (h2.trans h3)
      obtain ⟨hF, hV⟩ := hMove { live with store := allowStore } spent received
        hNonneg hSelf hClLive hStoreAllow hSpend hRecv
      have hPopF : sacBalOf sacId asset (LedgerState.popAuthFrame { received with events := ev })
          fromAddr = sacBalOf sacId asset received fromAddr := by cases fromAddr <;> rfl
      have hPopV : sacBalOf sacId asset (LedgerState.popAuthFrame { received with events := ev })
          (.contract vaultCtx.contractId) = sacBalOf sacId asset received (.contract vaultCtx.contractId) := rfl
      dsimp only
      rw [hPopF, hPopV]
      exact ⟨hNonneg, hSelf, hF, hV, by omega⟩

private theorem depositInternal_effect {vaultCtx : LedgerState.Context}
    {state next : LedgerState.State} {receiver fromAddr operator : StellarAsset.Address}
    {assets shares : Int}
    (ok : depositInternal vaultCtx state receiver assets shares fromAddr operator = .ok next) :
    0 ≤ assets ∧
    0 ≤ shares ∧
    0 ≤ FungibleToken.supplyOf vaultCtx.contractId state.store ∧
    decimalsOffsetOf vaultCtx.contractId next.store ≤ MAX_DECIMALS_OFFSET ∧
    decimalsOffsetOf vaultCtx.contractId next.store =
      decimalsOffsetOf vaultCtx.contractId state.store ∧
    FungibleToken.supplyOf vaultCtx.contractId next.store =
      FungibleToken.supplyOf vaultCtx.contractId state.store + shares ∧
    FungibleToken.supplyOf vaultCtx.contractId next.store +
        virtualShares (decimalsOffsetOf vaultCtx.contractId next.store).toNat ≤ maxI128 ∧
    FungibleToken.balOf vaultCtx.contractId next.store receiver =
      FungibleToken.balOf vaultCtx.contractId state.store receiver + shares ∧
    (∀ other, other ≠ receiver →
      FungibleToken.balOf vaultCtx.contractId next.store other =
        FungibleToken.balOf vaultCtx.contractId state.store other) ∧
    (∀ slot, slot.durability = .instance → slot.contract = vaultCtx.contractId →
      next.store slot = state.store slot) ∧
    ∃ sacId s1,
      querySacId vaultCtx state = .ok sacId ∧
      sacId ≠ vaultCtx.contractId ∧
      sacTransferIn vaultCtx state sacId fromAddr operator assets = .ok s1 ∧
      next.classic = s1.classic ∧
      (∀ slot, slot.contract = sacId → next.store slot = s1.store slot) := by
  unfold depositInternal at ok
  by_cases hANeg : assets < 0
  · simp [hANeg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hANeg, ↓reduceIte, Bind.bind, Except.bind] at ok
    by_cases hSNeg : shares < 0
    · simp [hSNeg, throw, throwThe, MonadExceptOf.throw] at ok
    · simp only [hSNeg, ↓reduceIte] at ok
      obtain ⟨off, hOffRead, ok⟩ := successfulBind ok
      have hOffEq := getDecimalsOffset_ok_eq_decimalsOffsetOf hOffRead
      by_cases hOffMax : MAX_DECIMALS_OFFSET < off
      · simp [hOffMax, throw, throwThe, MonadExceptOf.throw] at ok
      · simp only [hOffMax, ↓reduceIte] at ok
        obtain ⟨sup, hSupRead, ok⟩ := successfulBind ok
        have hSupEq := FungibleToken.totalSupply_ok_eq_supplyOf hSupRead
        by_cases hSupNeg : sup < 0
        · simp [hSupNeg, throw, throwThe, MonadExceptOf.throw] at ok
        · simp only [hSupNeg, ↓reduceIte] at ok
          by_cases hF1 : !(FitsI128 (sup + shares))
          · simp [hF1, throw, throwThe, MonadExceptOf.throw] at ok
          · simp only [hF1, Bool.false_eq_true, ↓reduceIte] at ok
            by_cases hF2 : !(FitsI128 (sup + shares + virtualShares off.toNat))
            · simp [hF2, throw, throwThe, MonadExceptOf.throw] at ok
            · simp only [hF2, Bool.false_eq_true, ↓reduceIte] at ok
              have hFitsBound : FitsI128 (sup + shares + virtualShares off.toNat) := by
                cases hDec : decide (FitsI128 (sup + shares + virtualShares off.toNat)) with
                | false => simp [decide_eq_false_iff_not.mp hDec] at hF2
                | true => exact of_decide_eq_true hDec
              have hBoundLeMax : sup + shares + virtualShares off.toNat ≤ maxI128 :=
                (FungibleToken.fitsI128_iff _).mp hFitsBound |>.2
              obtain ⟨sacId, hSacId, ok⟩ := successfulBind ok
              obtain ⟨s1, hTrIn, ok⟩ := successfulBind ok
              obtain ⟨s2, hIncSup, hUpdBal⟩ := successfulBind ok
              have hS1VaultSlot : ∀ dur k, dur ≠ .temporary →
                  s1.store (vaultCtx.storage.slot dur k) =
                    state.store (vaultCtx.storage.slot dur k) := by
                intro dur k hDur
                exact (sacTransferIn_preserves_vault_non_nonce_slots hTrIn
                  (vaultCtx.storage.slot dur k) rfl
                  (fun key hEq => hDur (by
                    have hd := congrArg Host.Storage.Slot.durability hEq
                    dsimp [LedgerState.nonceSlot, Host.Storage.Context.slot] at hd
                    exact hd))).2
              have hSacNeVault : sacId ≠ vaultCtx.contractId :=
                (sacTransferIn_preserves_vault_non_nonce_slots hTrIn
                  (vaultCtx.storage.slot .instance virtualDecimalsOffsetKey) rfl
                  (fun key hEq => by cases congrArg Host.Storage.Slot.durability hEq)).1
              obtain ⟨_, _, hSupS2, hS2Slots⟩ := FungibleToken.increaseTotalSupply_effect hIncSup
              obtain ⟨_, hBalNext, hBalOtherNext, hNextSlots⟩ :=
                FungibleToken.updateBalances_credit_effect hUpdBal
              have hSupS1 : FungibleToken.supplyOf vaultCtx.contractId s1.store =
                  FungibleToken.supplyOf vaultCtx.contractId state.store :=
                FungibleToken.supplyOf_congr (hS1VaultSlot .persistent _ (by decide))
              have hSupNext : FungibleToken.supplyOf vaultCtx.contractId next.store =
                  FungibleToken.supplyOf vaultCtx.contractId state.store + shares := by
                have hNextEqS2 : FungibleToken.supplyOf vaultCtx.contractId next.store =
                    FungibleToken.supplyOf vaultCtx.contractId s2.store :=
                  FungibleToken.supplyOf_congr (hNextSlots _ (by
                    intro h; exact FungibleToken.balanceKey_ne_totalSupplyKey receiver
                      (congrArg Host.Storage.Slot.key h).symm))
                rw [hNextEqS2, hSupS2, hSupS1]
              have hInstPres : ∀ slot, slot.durability = .instance →
                  slot.contract = vaultCtx.contractId → next.store slot = state.store slot := by
                intro slot hDur hCon
                have hA : next.store slot = s2.store slot :=
                  hNextSlots slot (by intro h; rw [h] at hDur; cases hDur)
                have hB : s2.store slot = s1.store slot :=
                  hS2Slots slot (by intro h; rw [h] at hDur; cases hDur)
                have hSlotForm : slot = vaultCtx.storage.slot .instance slot.key := by
                  cases slot; cases hDur; dsimp at hCon; subst hCon; rfl
                have hC : s1.store slot = state.store slot := by
                  rw [hSlotForm]; exact hS1VaultSlot .instance _ (by decide)
                exact hA.trans (hB.trans hC)
              have hOffNext : decimalsOffsetOf vaultCtx.contractId next.store =
                  decimalsOffsetOf vaultCtx.contractId state.store :=
                decimalsOffsetOf_congr (hInstPres _ rfl rfl)
              have hBalRecFinal : FungibleToken.balOf vaultCtx.contractId next.store receiver =
                  FungibleToken.balOf vaultCtx.contractId state.store receiver + shares := by
                have hS2EqS1 : FungibleToken.balOf vaultCtx.contractId s2.store receiver =
                    FungibleToken.balOf vaultCtx.contractId s1.store receiver :=
                  FungibleToken.balOf_congr (hS2Slots _ (by
                    intro h; exact FungibleToken.balanceKey_ne_totalSupplyKey receiver
                      (congrArg Host.Storage.Slot.key h)))
                have hS1EqSt : FungibleToken.balOf vaultCtx.contractId s1.store receiver =
                    FungibleToken.balOf vaultCtx.contractId state.store receiver :=
                  FungibleToken.balOf_congr (hS1VaultSlot .persistent _ (by decide))
                rw [hBalNext, hS2EqS1, hS1EqSt]
              have hBalOtherFinal : ∀ other, other ≠ receiver →
                  FungibleToken.balOf vaultCtx.contractId next.store other =
                    FungibleToken.balOf vaultCtx.contractId state.store other := by
                intro other hNe
                have h1 := hBalOtherNext other hNe
                have h2 : FungibleToken.balOf vaultCtx.contractId s2.store other =
                    FungibleToken.balOf vaultCtx.contractId s1.store other :=
                  FungibleToken.balOf_congr (hS2Slots _ (by
                    intro h; exact FungibleToken.balanceKey_ne_totalSupplyKey other
                      (congrArg Host.Storage.Slot.key h)))
                have h3 : FungibleToken.balOf vaultCtx.contractId s1.store other =
                    FungibleToken.balOf vaultCtx.contractId state.store other :=
                  FungibleToken.balOf_congr (hS1VaultSlot .persistent _ (by decide))
                exact h1.trans (h2.trans h3)
              have hClassicPres : next.classic = s1.classic := by
                have hc2 : next.classic = s2.classic := by
                  unfold FungibleToken.updateBalances at hUpdBal
                  simp only [hSNeg, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at hUpdBal
                  obtain ⟨_, hGetB, hUpdBal⟩ := successfulBind hUpdBal
                  dsimp only at hUpdBal
                  split at hUpdBal
                  · obtain ⟨_, _, hDone⟩ := successfulBind hUpdBal; cases hDone; rfl
                  · simp [throw, throwThe, MonadExceptOf.throw] at hUpdBal
                have hc1 : s2.classic = s1.classic := by
                  unfold FungibleToken.increaseTotalSupply at hIncSup
                  simp only [hSNeg, ↓reduceIte, Bind.bind, Except.bind] at hIncSup
                  obtain ⟨_, _, hIncSup⟩ := successfulBind hIncSup
                  split at hIncSup
                  · obtain ⟨_, _, hDone⟩ := successfulBind hIncSup; cases hDone; rfl
                  · simp [throw, throwThe, MonadExceptOf.throw] at hIncSup
                exact hc2.trans hc1
              have hSacSlotsPres : ∀ slot, slot.contract = sacId → next.store slot = s1.store slot := by
                intro slot hCon
                have h1 : next.store slot = s2.store slot :=
                  hNextSlots slot (by intro h; rw [h] at hCon; exact hSacNeVault hCon.symm)
                have h2 : s2.store slot = s1.store slot :=
                  hS2Slots slot (by intro h; rw [h] at hCon; exact hSacNeVault hCon.symm)
                exact h1.trans h2
              refine ⟨Int.not_lt.mp hANeg, Int.not_lt.mp hSNeg,
                by rw [← hSupEq]; exact Int.not_lt.mp hSupNeg,
                by rw [hOffNext, ← hOffEq]; exact UInt32.not_lt.mp hOffMax,
                hOffNext, hSupNext, ?_, hBalRecFinal, hBalOtherFinal, hInstPres,
                sacId, s1, hSacId, hSacNeVault, hTrIn, hClassicPres, hSacSlotsPres⟩
              rw [hSupNext, hOffNext, ← hSupEq, ← hOffEq]
              exact hBoundLeMax

/-! ## The 7 Flagship OpenZeppelin ERC-4626 Vault Security & Conservation Theorems -/

/-- 1. `deposit_zero_shares_positive_assets_rejected`:
Any positive deposit (`0 < assets`) that previews to `0` shares NEVER succeeds with `0` shares,
and whenever `operator` authorization and `previewDepositState` succeed with `0` shares (and
`maxMintUnderSupplyBoundState` reads storage), `deposit` ALWAYS aborts with `vaultZeroShares`
(`.contractError 411`) and rolls back atomically — preventing silent 0-share user donation. -/
theorem deposit_zero_shares_positive_assets_rejected (vaultCtx : LedgerState.Context)
    (state : LedgerState.State) (assets : Int)
    (receiver fromAddr operator : StellarAsset.Address) (pos : 0 < assets) :
    (∀ next, deposit vaultCtx state assets receiver fromAddr operator ≠ .ok (0, next)) ∧
    (∀ sAuth sPrev bound,
      LedgerState.authorizeAddress vaultCtx state operator.toStrKey = .ok sAuth →
      previewDepositState vaultCtx sAuth assets = .ok (0, sPrev) →
      maxMintUnderSupplyBoundState vaultCtx sPrev = .ok bound →
      deposit vaultCtx state assets receiver fromAddr operator = .error vaultZeroShares ∧
      LedgerState.runAtomic
        (fun s a => deposit vaultCtx s a receiver fromAddr operator) state assets =
          (.error vaultZeroShares, state)) := by
  have hBoundNonneg : ∀ st b, maxMintUnderSupplyBoundState vaultCtx st = .ok b → 0 ≤ b := by
    intro st b hB
    unfold maxMintUnderSupplyBoundState at hB
    obtain ⟨off, _, hB⟩ := successfulBind hB
    by_cases hEx : MAX_DECIMALS_OFFSET < off
    · simp [hEx, Pure.pure, Except.pure] at hB; subst b; omega
    · simp only [hEx, ↓reduceIte, Bind.bind, Except.bind] at hB
      obtain ⟨sup, _, hDone⟩ := successfulBind hB
      cases hDone
      exact maxMintUnderSupplyBound_nonneg sup off.toNat
  refine ⟨?_, ?_⟩
  · intro next hOk
    unfold deposit at hOk
    obtain ⟨sAuth, _, hOk⟩ := successfulBind hOk
    obtain ⟨⟨shares, sPrev⟩, _, hOk⟩ := successfulBind hOk
    obtain ⟨bound, hB, hOk⟩ := successfulBind hOk
    have hGe0 := hBoundNonneg sPrev bound hB
    by_cases hEx : bound < shares
    · simp [hEx, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOk
    · simp only [hEx, ↓reduceIte] at hOk
      by_cases hZ : shares = 0 ∧ 0 < assets
      · simp [hZ, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOk
      · simp only [hZ, ↓reduceIte, Bind.bind, Except.bind] at hOk
        obtain ⟨sDep, _, hDone⟩ := successfulBind hOk
        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hDone
        obtain ⟨hShZero, _⟩ := hDone
        exact hZ ⟨hShZero, pos⟩
  · intro sAuth sPrev bound hAuth hPrev hB
    have hNotLt : ¬(bound < 0) := Int.not_lt.mpr (hBoundNonneg sPrev bound hB)
    have hErr : deposit vaultCtx state assets receiver fromAddr operator =
        .error vaultZeroShares := by
      simp [deposit, hAuth, hPrev, hB, hNotLt, pos, Bind.bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw]
    exact ⟨hErr, LedgerState.runAtomic_error hErr⟩

/-- 2. `redeem_zero_assets_positive_shares_rejected`:
Any positive redemption (`0 < shares`) that yields `0` underlying assets NEVER succeeds with `0`
assets, and whenever `operator` authorization, `maxRedeemState`, and `previewRedeemState`
evaluate to `0` assets, `redeem` ALWAYS aborts (with `vaultExceededMaxRedeem` when
`maxShares < shares`, or `vaultZeroAssets` when `shares ≤ maxShares`) and rolls back atomically. -/
theorem redeem_zero_assets_positive_shares_rejected (vaultCtx : LedgerState.Context)
    (state : LedgerState.State) (shares : Int)
    (receiver owner operator : StellarAsset.Address) (pos : 0 < shares) :
    (∀ next, redeem vaultCtx state shares receiver owner operator ≠ .ok (0, next)) ∧
    (∀ sAuth maxShares sMax sPrev,
      LedgerState.authorizeAddress vaultCtx state operator.toStrKey = .ok sAuth →
      maxRedeemState vaultCtx sAuth owner = .ok (maxShares, sMax) →
      previewRedeemState vaultCtx sMax shares = .ok (0, sPrev) →
      let expectedErr :=
        if maxShares < shares then vaultExceededMaxRedeem else vaultZeroAssets
      redeem vaultCtx state shares receiver owner operator = .error expectedErr ∧
      LedgerState.runAtomic
        (fun s sh => redeem vaultCtx s sh receiver owner operator) state shares =
          (.error expectedErr, state)) := by
  have hNotNeg : ¬(shares < 0) := by omega
  refine ⟨?_, ?_⟩
  · intro next hOk
    unfold redeem at hOk
    obtain ⟨sAuth, _, hOk⟩ := successfulBind hOk
    simp only [hNotNeg, ↓reduceIte, Bind.bind, Except.bind] at hOk
    obtain ⟨⟨maxShares, sMax⟩, _, hOk⟩ := successfulBind hOk
    by_cases hEx : maxShares < shares
    · simp [hEx, throw, throwThe, MonadExceptOf.throw] at hOk
    · simp only [hEx, ↓reduceIte] at hOk
      obtain ⟨⟨assets, sPrev⟩, _, hOk⟩ := successfulBind hOk
      by_cases hZ : assets = 0 ∧ 0 < shares
      · simp [hZ, throw, throwThe, MonadExceptOf.throw] at hOk
      · simp only [hZ, ↓reduceIte] at hOk
        obtain ⟨sWdr, _, hDone⟩ := successfulBind hOk
        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hDone
        obtain ⟨hAsZero, _⟩ := hDone
        exact hZ ⟨hAsZero, pos⟩
  · intro sAuth maxShares sMax sPrev hAuth hMax hPrev
    dsimp only
    by_cases hEx : maxShares < shares
    · have hErr : redeem vaultCtx state shares receiver owner operator =
          .error vaultExceededMaxRedeem := by
        simp [redeem, hAuth, hNotNeg, hMax, hEx, Bind.bind, Except.bind,
          throw, throwThe, MonadExceptOf.throw]
      simp only [hEx, ↓reduceIte]
      exact ⟨hErr, LedgerState.runAtomic_error hErr⟩
    · have hErr : redeem vaultCtx state shares receiver owner operator =
          .error vaultZeroAssets := by
        simp [redeem, hAuth, hNotNeg, hMax, hEx, hPrev, pos, Bind.bind, Except.bind,
          throw, throwThe, MonadExceptOf.throw]
      simp only [hEx, ↓reduceIte]
      exact ⟨hErr, LedgerState.runAtomic_error hErr⟩

/-- 3. `supply_bound_prevents_conversion_lock`:
After ANY successful `deposit`, `mint`, `cappedDeposit`, or `cappedMint`, the updated share
supply satisfies `totalSupply' + 10^offset ≤ 2^127 - 1` (`maxI128`) and `offset ≤ 10`,
preventing OpenZeppelin's documented permanent-exit-lock overflow on future conversions;
moreover `cappedDeposit` and `cappedMint` additionally enforce `totalSupply' ≤ cap`. -/
theorem supply_bound_prevents_conversion_lock {vaultCtx : LedgerState.Context}
    {state next : LedgerState.State} {amount out : Int}
    {receiver fromAddr operator : StellarAsset.Address} :
    (deposit vaultCtx state amount receiver fromAddr operator = .ok (out, next) →
      decimalsOffsetOf vaultCtx.contractId next.store ≤ MAX_DECIMALS_OFFSET ∧
      FungibleToken.supplyOf vaultCtx.contractId next.store +
        virtualShares (decimalsOffsetOf vaultCtx.contractId next.store).toNat ≤ maxI128) ∧
    (mint vaultCtx state amount receiver fromAddr operator = .ok (out, next) →
      decimalsOffsetOf vaultCtx.contractId next.store ≤ MAX_DECIMALS_OFFSET ∧
      FungibleToken.supplyOf vaultCtx.contractId next.store +
        virtualShares (decimalsOffsetOf vaultCtx.contractId next.store).toNat ≤ maxI128) ∧
    (cappedDeposit vaultCtx state amount receiver fromAddr operator = .ok (out, next) →
      ∃ cap, FungibleToken.capOf vaultCtx.contractId next.store = some cap ∧
        FungibleToken.supplyOf vaultCtx.contractId next.store ≤ cap ∧
        FungibleToken.supplyOf vaultCtx.contractId next.store +
          virtualShares (decimalsOffsetOf vaultCtx.contractId next.store).toNat ≤ maxI128) ∧
    (cappedMint vaultCtx state amount receiver fromAddr operator = .ok (out, next) →
      ∃ cap, FungibleToken.capOf vaultCtx.contractId next.store = some cap ∧
        FungibleToken.supplyOf vaultCtx.contractId next.store ≤ cap ∧
        FungibleToken.supplyOf vaultCtx.contractId next.store +
          virtualShares (decimalsOffsetOf vaultCtx.contractId next.store).toNat ≤ maxI128) := by
  have hDepCore : ∀ st a o nx,
      deposit vaultCtx st a receiver fromAddr operator = .ok (o, nx) →
      decimalsOffsetOf vaultCtx.contractId nx.store ≤ MAX_DECIMALS_OFFSET ∧
      FungibleToken.supplyOf vaultCtx.contractId nx.store =
        FungibleToken.supplyOf vaultCtx.contractId st.store + o ∧
      FungibleToken.supplyOf vaultCtx.contractId nx.store +
        virtualShares (decimalsOffsetOf vaultCtx.contractId nx.store).toNat ≤ maxI128 ∧
      FungibleToken.capOf vaultCtx.contractId nx.store =
        FungibleToken.capOf vaultCtx.contractId st.store := by
    intro st a o nx hOk
    unfold deposit at hOk
    obtain ⟨sAuth, hAuth, hOk⟩ := successfulBind hOk
    obtain ⟨⟨shares, sPrev⟩, hPrev, hOk⟩ := successfulBind hOk
    obtain ⟨bound, _, hOk⟩ := successfulBind hOk
    by_cases hEx : bound < shares
    · simp [hEx, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOk
    · simp only [hEx, ↓reduceIte] at hOk
      by_cases hZ : shares = 0 ∧ 0 < a
      · simp [hZ, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOk
      · simp only [hZ, ↓reduceIte, Bind.bind, Except.bind] at hOk
        obtain ⟨sDep, hDepInt, hDone⟩ := successfulBind hOk
        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hDone
        obtain ⟨rfl, rfl⟩ := hDone
        obtain ⟨_, _, _, hOffLe, _, hSupDep, hBound, _, _, hInstDep, _⟩ :=
          depositInternal_effect hDepInt
        have hSupPrev : FungibleToken.supplyOf vaultCtx.contractId sPrev.store =
            FungibleToken.supplyOf vaultCtx.contractId sAuth.store :=
          FungibleToken.supplyOf_congr
            (checkedConvertToShares_preserves_vault_slots hPrev _ rfl).1
        have hSupAuth : FungibleToken.supplyOf vaultCtx.contractId sAuth.store =
            FungibleToken.supplyOf vaultCtx.contractId st.store :=
          (FungibleToken.authorizeAddress_preserves_token_projections hAuth).2.1
        have hCapDep : FungibleToken.capOf vaultCtx.contractId sDep.store =
            FungibleToken.capOf vaultCtx.contractId sPrev.store :=
          FungibleToken.capOf_congr (hInstDep _ rfl rfl)
        have hCapPrev : FungibleToken.capOf vaultCtx.contractId sPrev.store =
            FungibleToken.capOf vaultCtx.contractId sAuth.store :=
          FungibleToken.capOf_congr
            (checkedConvertToShares_preserves_vault_slots hPrev _ rfl).1
        have hCapAuth : FungibleToken.capOf vaultCtx.contractId sAuth.store =
            FungibleToken.capOf vaultCtx.contractId st.store :=
          (FungibleToken.authorizeAddress_preserves_token_projections hAuth).2.2.2
        exact ⟨hOffLe, by dsimp [emitDeposit]; rw [hSupDep, hSupPrev, hSupAuth],
          by dsimp [emitDeposit]; exact hBound,
          by dsimp [emitDeposit]; exact hCapDep.trans (hCapPrev.trans hCapAuth)⟩
  have hMintCore : ∀ st sh o nx,
      mint vaultCtx st sh receiver fromAddr operator = .ok (o, nx) →
      decimalsOffsetOf vaultCtx.contractId nx.store ≤ MAX_DECIMALS_OFFSET ∧
      FungibleToken.supplyOf vaultCtx.contractId nx.store =
        FungibleToken.supplyOf vaultCtx.contractId st.store + sh ∧
      FungibleToken.supplyOf vaultCtx.contractId nx.store +
        virtualShares (decimalsOffsetOf vaultCtx.contractId nx.store).toNat ≤ maxI128 ∧
      FungibleToken.capOf vaultCtx.contractId nx.store =
        FungibleToken.capOf vaultCtx.contractId st.store := by
    intro st sh o nx hOk
    unfold mint at hOk
    obtain ⟨sAuth, hAuth, hOk⟩ := successfulBind hOk
    by_cases hNeg : sh < 0
    · simp [hNeg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOk
    · simp only [hNeg, ↓reduceIte, Bind.bind, Except.bind] at hOk
      obtain ⟨⟨maxSh, sMax⟩, hMax, hOk⟩ := successfulBind hOk
      by_cases hEx : maxSh < sh
      · simp [hEx, throw, throwThe, MonadExceptOf.throw] at hOk
      · simp only [hEx, ↓reduceIte] at hOk
        obtain ⟨⟨assets, sPrev⟩, hPrev, hOk⟩ := successfulBind hOk
        obtain ⟨sDep, hDepInt, hDone⟩ := successfulBind hOk
        simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hDone
        obtain ⟨rfl, rfl⟩ := hDone
        obtain ⟨_, _, _, hOffLe, _, hSupDep, hBound, _, _, hInstDep, _⟩ :=
          depositInternal_effect hDepInt
        have hSupPrev : FungibleToken.supplyOf vaultCtx.contractId sPrev.store =
            FungibleToken.supplyOf vaultCtx.contractId sMax.store :=
          FungibleToken.supplyOf_congr
            (checkedConvertToAssets_preserves_vault_slots hPrev _ rfl).1
        have hSupMax : FungibleToken.supplyOf vaultCtx.contractId sMax.store =
            FungibleToken.supplyOf vaultCtx.contractId sAuth.store :=
          FungibleToken.supplyOf_congr
            (maxMintState_preserves_vault_slots hMax _ rfl).1
        have hSupAuth : FungibleToken.supplyOf vaultCtx.contractId sAuth.store =
            FungibleToken.supplyOf vaultCtx.contractId st.store :=
          (FungibleToken.authorizeAddress_preserves_token_projections hAuth).2.1
        have hCapDep : FungibleToken.capOf vaultCtx.contractId sDep.store =
            FungibleToken.capOf vaultCtx.contractId sPrev.store :=
          FungibleToken.capOf_congr (hInstDep _ rfl rfl)
        have hCapPrev : FungibleToken.capOf vaultCtx.contractId sPrev.store =
            FungibleToken.capOf vaultCtx.contractId sMax.store :=
          FungibleToken.capOf_congr
            (checkedConvertToAssets_preserves_vault_slots hPrev _ rfl).1
        have hCapMax : FungibleToken.capOf vaultCtx.contractId sMax.store =
            FungibleToken.capOf vaultCtx.contractId sAuth.store :=
          FungibleToken.capOf_congr
            (maxMintState_preserves_vault_slots hMax _ rfl).1
        have hCapAuth : FungibleToken.capOf vaultCtx.contractId sAuth.store =
            FungibleToken.capOf vaultCtx.contractId st.store :=
          (FungibleToken.authorizeAddress_preserves_token_projections hAuth).2.2.2
        exact ⟨hOffLe,
          by dsimp [emitDeposit]; rw [hSupDep, hSupPrev, hSupMax, hSupAuth],
          by dsimp [emitDeposit]; exact hBound,
          by dsimp [emitDeposit]; exact hCapDep.trans (hCapPrev.trans (hCapMax.trans hCapAuth))⟩
  have hCheckCap : ∀ st sh sup,
      FungibleToken.checkCap vaultCtx st sh sup = .ok () →
      ∃ cap, FungibleToken.capOf vaultCtx.contractId st.store = some cap ∧ sup + sh ≤ cap := by
    intro st sh sup hC
    unfold FungibleToken.checkCap at hC
    obtain ⟨cap, hQ, hC⟩ := successfulBind hC
    have hCapEq := FungibleToken.queryCap_ok_eq_capOf hQ
    by_cases hF : FitsI128 (sup + sh)
    · simp only [hF, ↓reduceDIte] at hC
      by_cases hGt : cap < sup + sh
      · simp [hGt, throw, throwThe, MonadExceptOf.throw] at hC
      · exact ⟨cap, hCapEq, Int.not_lt.mp hGt⟩
    · simp [hF, throw, throwThe, MonadExceptOf.throw] at hC
  refine ⟨fun h => ⟨(hDepCore _ _ _ _ h).1, (hDepCore _ _ _ _ h).2.2.1⟩,
    fun h => ⟨(hMintCore _ _ _ _ h).1, (hMintCore _ _ _ _ h).2.2.1⟩, ?_, ?_⟩
  · intro hOk
    unfold cappedDeposit at hOk
    obtain ⟨⟨pShares, sPrev⟩, hPrev1, hOk⟩ := successfulBind hOk
    obtain ⟨sup, hSupRead, hOk⟩ := successfulBind hOk
    have hSupEq := FungibleToken.totalSupply_ok_eq_supplyOf hSupRead
    obtain ⟨_, hCapOk, hDepOk⟩ := successfulBind hOk
    obtain ⟨cap, hCapOf, hLeCap⟩ := hCheckCap sPrev pShares sup hCapOk
    obtain ⟨_, hSupNext, hBound, hCapPres⟩ := hDepCore sPrev amount out next hDepOk
    -- Show `out = pShares` because `deposit` recomputes `previewDeposit` against unchanged vault/SAC balances
    have hOutEq : out = pShares := by
      unfold deposit at hDepOk
      obtain ⟨sAuth, hAuth, hDepOk⟩ := successfulBind hDepOk
      obtain ⟨⟨shares2, sPrev2⟩, hPrev2, hDepOk⟩ := successfulBind hDepOk
      obtain ⟨bound, _, hDepOk⟩ := successfulBind hDepOk
      by_cases hB : bound < shares2
      · simp [hB, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hDepOk
      · simp only [hB, ↓reduceIte] at hDepOk
        by_cases hZ : shares2 = 0 ∧ 0 < amount
        · simp [hZ, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hDepOk
        · simp only [hZ, ↓reduceIte] at hDepOk
          obtain ⟨sDep, hDepInt, hDone⟩ := successfulBind hDepOk
          simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hDone
          obtain ⟨hEqOut, _⟩ := hDone
          subst hEqOut
          obtain ⟨_, _, _, _, _, _, _, _, _, _, sacId, _, hQSac, _, _, _, _⟩ :=
            depositInternal_effect hDepInt
          obtain ⟨_, _, hVPres1, hValPres1, hShEq1⟩ := previewDepositState_ok_spec hPrev1
          obtain ⟨_, _, hVPres2, _, hShEq2⟩ := previewDepositState_ok_spec hPrev2
          have hAOfPrev2 : assetOf vaultCtx.contractId sPrev2.store = some (.contract sacId) := by
            unfold querySacId at hQSac
            obtain ⟨a, hQA, hQEq⟩ := successfulBind hQSac
            have hAOf := queryAsset_ok_eq_assetOf hQA
            cases a with
            | account _ => simp [throw, throwThe, MonadExceptOf.throw] at hQEq
            | contract cid =>
              simp only [Pure.pure, Except.pure, Except.ok.injEq] at hQEq
              subst cid; exact hAOf
          have hAOfAuth : assetOf vaultCtx.contractId sAuth.store = some (.contract sacId) :=
            (assetOf_congr (hVPres2 _ rfl)).symm.trans hAOfPrev2
          have hAuthNonTemp : ∀ c dur k, dur ≠ .temporary →
              sAuth.store ⟨c, dur, k⟩ = sPrev.store ⟨c, dur, k⟩ :=
            fun c dur k hDur => LedgerState.authorizeAddress_preserves_non_nonce_slots hAuth
              ⟨c, dur, k⟩ (fun key hEq => hDur (congrArg Host.Storage.Slot.durability hEq))
          have hAOfState : assetOf vaultCtx.contractId state.store = some (.contract sacId) := by
            have h1 := assetOf_congr (hAuthNonTemp vaultCtx.contractId .instance assetAddressKey
              (by intro h; cases h))
            have h2 := assetOf_congr (hVPres1 ⟨vaultCtx.contractId, .instance, assetAddressKey⟩ rfl)
            exact (h1.trans h2).symm.trans hAOfAuth
          have hSacBalEq : sacContractBalOf sacId sAuth.store vaultCtx.contractId =
              sacContractBalOf sacId state.store vaultCtx.contractId := by
            unfold sacContractBalOf
            have h1 : Host.Storage.valueAt sAuth.store
                ⟨sacId, .persistent, SacContractBalance.key vaultCtx.contractId⟩ =
                Host.Storage.valueAt sPrev.store
                ⟨sacId, .persistent, SacContractBalance.key vaultCtx.contractId⟩ := by
              unfold Host.Storage.valueAt
              rw [hAuthNonTemp sacId .persistent _ (by intro h; cases h)]
            rw [h1, hValPres1]
          have hSupEqAuth : FungibleToken.supplyOf vaultCtx.contractId sAuth.store =
              FungibleToken.supplyOf vaultCtx.contractId state.store :=
            (FungibleToken.authorizeAddress_preserves_token_projections hAuth).2.1.trans
              (FungibleToken.supplyOf_congr (hVPres1 _ rfl))
          have hOffEqAuth : decimalsOffsetOf vaultCtx.contractId sAuth.store =
              decimalsOffsetOf vaultCtx.contractId state.store :=
            (decimalsOffsetOf_congr (hAuthNonTemp _ .instance _ (by intro h; cases h))).trans
              (decimalsOffsetOf_congr (hVPres1 _ rfl))
          rw [hShEq2 sacId hAOfAuth, hShEq1 sacId hAOfState, hSacBalEq, hSupEqAuth, hOffEqAuth]
    exact ⟨cap, hCapPres.trans hCapOf, by rw [hSupNext, hOutEq, ← hSupEq]; exact hLeCap, hBound⟩
  · intro hOk
    unfold cappedMint at hOk
    by_cases hNeg : amount < 0
    · simp [hNeg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hOk
    · simp only [hNeg, ↓reduceIte, Bind.bind, Except.bind] at hOk
      obtain ⟨sup, hSupRead, hOk⟩ := successfulBind hOk
      have hSupEq := FungibleToken.totalSupply_ok_eq_supplyOf hSupRead
      obtain ⟨_, hCapOk, hMintOk⟩ := successfulBind hOk
      obtain ⟨cap, hCapOf, hLeCap⟩ := hCheckCap state amount sup hCapOk
      obtain ⟨_, hSupNext, hBound, hCapPres⟩ := hMintCore state amount out next hMintOk
      exact ⟨cap, hCapPres.trans hCapOf, by rw [hSupNext, ← hSupEq]; exact hLeCap, hBound⟩

/-- 4. `deposit_then_redeem_no_free_money`:
For ALL `0 ≤ A`, `0 ≤ S`, `offset : Nat`, and `0 ≤ a`, depositing `a` underlying assets to
receive `s := previewDeposit A S offset a` shares and immediately redeeming those `s` shares in
the post-deposit state `(A + a, S + s)` yields `a_out := previewRedeem (A + a) (S + s) offset s ≤ a`. -/
theorem deposit_then_redeem_no_free_money {A S : Int} (hA : 0 ≤ A) (hS : 0 ≤ S)
    (offset : Nat) {a : Int} (ha : 0 ≤ a) :
    let s := previewDeposit A S offset a
    let a_out := previewRedeem (A + a) (S + s) offset s
    a_out ≤ a := by
  intro s a_out
  have hsNonneg : 0 ≤ s := previewDeposit_nonneg hA hS offset ha
  by_cases hsZero : s = 0
  · simp [a_out, previewRedeem, hsZero, ha]
  · have hEA : 1 ≤ effectiveAssets A := effectiveAssets_pos hA
    have hES : 1 ≤ effectiveSupply S offset := effectiveSupply_pos hS offset
    have hMul : s * effectiveAssets A ≤ a * effectiveSupply S offset :=
      previewDeposit_mul_le hA hS offset ha
    have hEffA : effectiveAssets (A + a) = effectiveAssets A + a := by
      unfold effectiveAssets; omega
    have hEffS : effectiveSupply (S + s) offset = effectiveSupply S offset + s := by
      unfold effectiveSupply; omega
    have hProdLe : s * effectiveAssets (A + a) ≤ a * effectiveSupply (S + s) offset := by
      rw [hEffA, hEffS, Int.mul_add, Int.mul_add, Int.mul_comm s a]
      omega
    have hDenPos : 0 < effectiveSupply (S + s) offset := by omega
    simpa [a_out, previewRedeem, hsZero, mulDivFloorNonneg] using
      ediv_le_of_le_mul hDenPos hProdLe

/-- 5a. `mint_then_redeem_no_free_money`:
Minting `0 ≤ s` shares pays `a_in := previewMint A S offset s` underlying assets (rounded up),
and immediately redeeming `s` shares in `(A + a_in, S + s)` returns `a_out ≤ a_in`. -/
theorem mint_then_redeem_no_free_money {A S : Int} (hA : 0 ≤ A) (hS : 0 ≤ S)
    (offset : Nat) {s : Int} (hs : 0 ≤ s) :
    let a_in := previewMint A S offset s
    let a_out := previewRedeem (A + a_in) (S + s) offset s
    a_out ≤ a_in := by
  intro a_in a_out
  have haInNonneg : 0 ≤ a_in := previewMint_nonneg hA hS offset hs
  by_cases hsZero : s = 0
  · simp [a_out, previewRedeem, hsZero, haInNonneg]
  · have hES : 1 ≤ effectiveSupply S offset := effectiveSupply_pos hS offset
    have hMul : s * effectiveAssets A ≤ a_in * effectiveSupply S offset :=
      le_previewMint_mul hA hS offset hs
    have hEffA : effectiveAssets (A + a_in) = effectiveAssets A + a_in := by
      unfold effectiveAssets; omega
    have hEffS : effectiveSupply (S + s) offset = effectiveSupply S offset + s := by
      unfold effectiveSupply; omega
    have hProdLe : s * effectiveAssets (A + a_in) ≤ a_in * effectiveSupply (S + s) offset := by
      rw [hEffA, hEffS, Int.mul_add, Int.mul_add, Int.mul_comm s a_in]
      omega
    have hDenPos : 0 < effectiveSupply (S + s) offset := by omega
    simpa [a_out, previewRedeem, hsZero, mulDivFloorNonneg] using
      ediv_le_of_le_mul hDenPos hProdLe

/-- 5b. `deposit_then_withdraw_no_free_money`:
Depositing `0 ≤ a` assets mints `s := previewDeposit A S offset a` shares, and any withdrawal of
`0 ≤ a_out` assets in `(A + a, S + s)` burning `s_burn := previewWithdraw (A + a) (S + s) offset a_out ≤ s`
satisfies `a_out ≤ a`. -/
theorem deposit_then_withdraw_no_free_money {A S : Int} (hA : 0 ≤ A) (hS : 0 ≤ S)
    (offset : Nat) {a a_out : Int} (ha : 0 ≤ a) (haOut : 0 ≤ a_out)
    (hBurnLe :
      previewWithdraw (A + a) (S + previewDeposit A S offset a) offset a_out ≤
        previewDeposit A S offset a) :
    a_out ≤ a := by
  let s := previewDeposit A S offset a
  let s_burn := previewWithdraw (A + a) (S + s) offset a_out
  have hsNonneg : 0 ≤ s := previewDeposit_nonneg hA hS offset ha
  have hEA : 1 ≤ effectiveAssets A := effectiveAssets_pos hA
  have hES : 1 ≤ effectiveSupply S offset := effectiveSupply_pos hS offset
  have hEffA : effectiveAssets (A + a) = effectiveAssets A + a := by
    unfold effectiveAssets; omega
  have hEffS : effectiveSupply (S + s) offset = effectiveSupply S offset + s := by
    unfold effectiveSupply; omega
  have hWdr : a_out * effectiveSupply (S + s) offset ≤ s_burn * effectiveAssets (A + a) :=
    le_previewWithdraw_mul (by omega) (by omega) offset haOut
  have hBurnMul : s_burn * effectiveAssets (A + a) ≤ s * effectiveAssets (A + a) :=
    Int.mul_le_mul_of_nonneg_right hBurnLe (by omega)
  have hDep : s * effectiveAssets A ≤ a * effectiveSupply S offset :=
    previewDeposit_mul_le hA hS offset ha
  have hDepPost : s * effectiveAssets (A + a) ≤ a * effectiveSupply (S + s) offset := by
    rw [hEffA, hEffS, Int.mul_add, Int.mul_add, Int.mul_comm s a]
    omega
  have hChain : a_out * effectiveSupply (S + s) offset ≤ a * effectiveSupply (S + s) offset :=
    Int.le_trans hWdr (Int.le_trans hBurnMul hDepPost)
  have hDenPos : 0 < effectiveSupply (S + s) offset := by omega
  exact Decidable.byContradiction fun hNot => by
    have hGt : a + 1 ≤ a_out := by omega
    have hStep : (a + 1) * effectiveSupply (S + s) offset ≤
        a_out * effectiveSupply (S + s) offset :=
      Int.mul_le_mul_of_nonneg_right hGt (by omega)
    rw [Int.add_mul, Int.one_mul] at hStep
    omega

/-- 6. `virtual_offset_donation_defense`:
When initial `totalSupply = 0` and an attacker donates `0 ≤ D` underlying assets (`totalAssets = D`),
a victim depositing `0 ≤ a` assets receives `previewDeposit D 0 offset a = (a * 10^offset) / (D + 1)`.
Consequently, zeroing out a positive deposit (`0 < a`) requires `D + 1 > a * 10^offset`
(i.e. `D ≥ a * 10^offset`: the attacker must donate at least `10^offset` times the victim's deposit!),
whereas whenever `D < a * 10^offset`, the victim receives `≥ 1` share. -/
theorem virtual_offset_donation_defense {D : Int} (hD : 0 ≤ D) (offset : Nat)
    {a : Int} (ha : 0 ≤ a) :
    previewDeposit D 0 offset a = (a * (10 : Int) ^ offset) / (D + 1) ∧
    (0 < a → (previewDeposit D 0 offset a = 0 ↔ a * (10 : Int) ^ offset ≤ D)) ∧
    (D < a * (10 : Int) ^ offset → 1 ≤ previewDeposit D 0 offset a) := by
  have hFormula : previewDeposit D 0 offset a = (a * (10 : Int) ^ offset) / (D + 1) := by
    unfold previewDeposit mulDivFloorNonneg effectiveSupply effectiveAssets virtualShares
    by_cases hZero : a = 0
    · subst hZero; simp
    · simp [hZero]
  have hPowPos : 1 ≤ (10 : Int) ^ offset := virtualShares_pos offset
  have hNumNonneg : 0 ≤ a * (10 : Int) ^ offset := Int.mul_nonneg ha (by omega)
  have hDenPos : 0 < D + 1 := by omega
  refine ⟨hFormula, ?_, ?_⟩
  · intro _
    rw [hFormula, ediv_eq_zero_iff hNumNonneg hDenPos]
    omega
  · intro hLt
    rw [hFormula]
    apply le_ediv_of_mul_le hDenPos
    rw [Int.one_mul]
    omega

/-- 7a. `negative_amounts_rejected`:
Negative `assets` on `deposit` / `withdraw` and negative `shares` on `mint` / `redeem`
always fail without mutating state under `LedgerState.runAtomic`. -/
theorem negative_amounts_rejected (vaultCtx : LedgerState.Context)
    (state sAuth : LedgerState.State)
    (receiver fromAddr owner operator : StellarAsset.Address) (amt : Int)
    (neg : amt < 0)
    (authed : LedgerState.authorizeAddress vaultCtx state operator.toStrKey = .ok sAuth) :
    deposit vaultCtx state amt receiver fromAddr operator = .error vaultInvalidAssetsAmount ∧
    withdraw vaultCtx state amt receiver owner operator = .error vaultInvalidAssetsAmount ∧
    mint vaultCtx state amt receiver fromAddr operator = .error vaultInvalidSharesAmount ∧
    redeem vaultCtx state amt receiver owner operator = .error vaultInvalidSharesAmount := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [deposit, previewDepositState, checkedConvertToShares, authed, neg,
      Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [withdraw, authed, neg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [mint, authed, neg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]
  · simp [redeem, authed, neg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

/-- 7b. `deposit_unauthorized_rollback`:
When `operator` authorization fails, `deposit` aborts immediately with that authorization error
and `LedgerState.runAtomic` rolls back `state` untouched. -/
theorem deposit_unauthorized_rollback (vaultCtx : LedgerState.Context)
    (state : LedgerState.State) (assets : Int)
    (receiver fromAddr operator : StellarAsset.Address) (authErr : HostError)
    (denied : LedgerState.authorizeAddress vaultCtx state operator.toStrKey = .error authErr) :
    deposit vaultCtx state assets receiver fromAddr operator = .error authErr ∧
    LedgerState.runAtomic
      (fun s a => deposit vaultCtx s a receiver fromAddr operator) state assets =
        (.error authErr, state) := by
  have hErr : deposit vaultCtx state assets receiver fromAddr operator = .error authErr := by
    simp [deposit, denied, Bind.bind, Except.bind]
  exact ⟨hErr, LedgerState.runAtomic_error hErr⟩

/-- 7c. `withdraw_insufficient_shares_rollback`:
Attempting to `withdraw` more assets than `maxWithdraw` (which converts `owner`'s share balance
to assets) aborts with `vaultExceededMaxWithdraw` and rolls back `state`; and if `owner`'s share
balance is smaller than the ceiling share burn `shares`, `withdraw` aborts with
`FungibleToken.insufficientBalance` and rolls back `state`. -/
theorem withdraw_insufficient_shares_rollback (vaultCtx : LedgerState.Context)
    (state sAuth sMax : LedgerState.State) (assets maxAssets : Int)
    (receiver owner operator : StellarAsset.Address)
    (nonneg : 0 ≤ assets)
    (authed : LedgerState.authorizeAddress vaultCtx state operator.toStrKey = .ok sAuth)
    (hMax : maxWithdrawState vaultCtx sAuth owner = .ok (maxAssets, sMax)) :
    (maxAssets < assets →
      withdraw vaultCtx state assets receiver owner operator =
        .error vaultExceededMaxWithdraw ∧
      LedgerState.runAtomic
        (fun s a => withdraw vaultCtx s a receiver owner operator) state assets =
          (.error vaultExceededMaxWithdraw, state)) ∧
    (assets ≤ maxAssets → operator = owner →
      ∀ shares sPrev ownerBal,
        previewWithdrawState vaultCtx sMax assets = .ok (shares, sPrev) →
        0 ≤ shares →
        FungibleToken.balance vaultCtx sPrev owner = .ok ownerBal →
        ownerBal < shares →
        withdraw vaultCtx state assets receiver owner operator =
          .error FungibleToken.insufficientBalance ∧
        LedgerState.runAtomic
          (fun s a => withdraw vaultCtx s a receiver owner operator) state assets =
            (.error FungibleToken.insufficientBalance, state)) := by
  have hNotNeg : ¬(assets < 0) := Int.not_lt.mpr nonneg
  refine ⟨?_, ?_⟩
  · intro hGt
    have hErr : withdraw vaultCtx state assets receiver owner operator =
        .error vaultExceededMaxWithdraw := by
      simp [withdraw, authed, hNotNeg, hMax, hGt, Bind.bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw]
    exact ⟨hErr, LedgerState.runAtomic_error hErr⟩
  · intro hLe hOpEq shares sPrev ownerBal hPrev hShNonneg hBal hIns
    subst owner
    have hNotGt : ¬(maxAssets < assets) := Int.not_lt.mpr hLe
    have hShNotNeg : ¬(shares < 0) := Int.not_lt.mpr hShNonneg
    have hErr : withdraw vaultCtx state assets receiver operator operator =
        .error FungibleToken.insufficientBalance := by
      simp [withdraw, withdrawInternal, FungibleToken.updateBalances, FungibleToken.debitBalance,
        authed, hNotNeg, hMax, hNotGt, hPrev, hShNotNeg, hBal, hIns,
        Bind.bind, Except.bind, Pure.pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw]
    exact ⟨hErr, LedgerState.runAtomic_error hErr⟩

/-- 7d. `deposit_conserves_underlying_sac_and_share_supply`:
On any successful `deposit` (with underlying SAC `asset`, non-issuer `fromAddr`, and
`fromAddr ≠ .contract vaultCtx.contractId`), underlying SAC balances between `fromAddr` and the
vault contract are strictly conserved (`sacBal(from)' = sacBal(from) - assets`,
`sacBal(vault)' = sacBal(vault) + assets`, and their sum is invariant), while vault share
`balOf(receiver)` and `supplyOf` both increase by exact `shares` (leaving all other share
holders' balances untouched). -/
theorem deposit_conserves_underlying_sac_and_share_supply {vaultCtx : LedgerState.Context}
    {state next : LedgerState.State} {assets shares : Int}
    {receiver fromAddr operator : StellarAsset.Address}
    {sacId : Auth.ContractId} {asset : ContractId.Asset}
    (ok : deposit vaultCtx state assets receiver fromAddr operator = .ok (shares, next))
    (hQuerySac : querySacId vaultCtx state = .ok sacId)
    (hAsset : SacMetadata.asset (sacContext vaultCtx sacId).storage state.store = .ok asset)
    (notVaultSelf : fromAddr ≠ .contract vaultCtx.contractId)
    (notIssuer : ∀ aid, fromAddr = .account aid → SacClassic.isIssuer asset aid = false) :
    0 ≤ assets ∧
    0 ≤ shares ∧
    sacId ≠ vaultCtx.contractId ∧
    sacBalOf sacId asset next fromAddr = sacBalOf sacId asset state fromAddr - assets ∧
    sacBalOf sacId asset next (.contract vaultCtx.contractId) =
      sacBalOf sacId asset state (.contract vaultCtx.contractId) + assets ∧
    sacBalOf sacId asset next fromAddr +
        sacBalOf sacId asset next (.contract vaultCtx.contractId) =
      sacBalOf sacId asset state fromAddr +
        sacBalOf sacId asset state (.contract vaultCtx.contractId) ∧
    FungibleToken.balOf vaultCtx.contractId next.store receiver =
      FungibleToken.balOf vaultCtx.contractId state.store receiver + shares ∧
    (∀ other, other ≠ receiver →
      FungibleToken.balOf vaultCtx.contractId next.store other =
        FungibleToken.balOf vaultCtx.contractId state.store other) ∧
    FungibleToken.supplyOf vaultCtx.contractId next.store =
      FungibleToken.supplyOf vaultCtx.contractId state.store + shares ∧
    FungibleToken.supplyOf vaultCtx.contractId next.store +
        virtualShares (decimalsOffsetOf vaultCtx.contractId next.store).toNat ≤ maxI128 := by
  unfold deposit at ok
  obtain ⟨sAuth, hAuth, ok⟩ := successfulBind ok
  obtain ⟨⟨shPrev, sPrev⟩, hPrev, ok⟩ := successfulBind ok
  obtain ⟨bound, _, ok⟩ := successfulBind ok
  by_cases hEx : bound < shPrev
  · simp [hEx, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
  · simp only [hEx, ↓reduceIte] at ok
    by_cases hZ : shPrev = 0 ∧ 0 < assets
    · simp [hZ, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at ok
    · simp only [hZ, ↓reduceIte, Bind.bind, Except.bind] at ok
      obtain ⟨sDep, hDepInt, hDone⟩ := successfulBind ok
      simp only [Pure.pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hDone
      obtain ⟨rfl, rfl⟩ := hDone
      obtain ⟨hANonneg, hSNonneg, _, _, _, hSupDep, hBoundDep, hBalRecDep, hBalOtherDep, _,
        sacId', s1, hSacIdPrev, hSacNeVault, hTrIn, hClDep, hSacSlotsDep⟩ :=
        depositInternal_effect hDepInt
      -- Show `sacId' = sacId` because `.instance` `AssetAddress` on `vaultCtx.contractId` is preserved across `sAuth` and `sPrev`
      have hAssetOfState : assetOf vaultCtx.contractId state.store = some (.contract sacId) := by
        unfold querySacId at hQuerySac
        obtain ⟨a, hQA, hQEq⟩ := successfulBind hQuerySac
        have hAOf := queryAsset_ok_eq_assetOf hQA
        cases a with
        | account _ => simp [throw, throwThe, MonadExceptOf.throw] at hQEq
        | contract cid =>
          simp only [Pure.pure, Except.pure, Except.ok.injEq] at hQEq
          subst cid; exact hAOf
      have hAssetOfPrev : assetOf vaultCtx.contractId sPrev.store = some (.contract sacId') := by
        unfold querySacId at hSacIdPrev
        obtain ⟨a, hQA, hQEq⟩ := successfulBind hSacIdPrev
        have hAOf := queryAsset_ok_eq_assetOf hQA
        cases a with
        | account _ => simp [throw, throwThe, MonadExceptOf.throw] at hQEq
        | contract cid =>
          simp only [Pure.pure, Except.pure, Except.ok.injEq] at hQEq
          subst cid; exact hAOf
      have hAssetPres : assetOf vaultCtx.contractId sPrev.store =
          assetOf vaultCtx.contractId state.store := by
        apply assetOf_congr
        have hp1 := (checkedConvertToShares_preserves_vault_slots hPrev
          ⟨vaultCtx.contractId, .instance, assetAddressKey⟩ rfl).1
        have hp2 := LedgerState.authorizeAddress_preserves_non_nonce_slots hAuth
          ⟨vaultCtx.contractId, .instance, assetAddressKey⟩
          (fun k hEq => by cases congrArg Host.Storage.Slot.durability hEq)
        exact hp1.trans hp2
      have hSacSame : sacId' = sacId := by
        rw [hAssetPres, hAssetOfState] at hAssetOfPrev
        cases hAssetOfPrev; rfl
      subst sacId'
      obtain ⟨_, hPrevCl1, _, hPrevValPres, _⟩ := previewDepositState_ok_spec hPrev
      have hAuthCl : sAuth.classic = state.classic :=
        (LedgerState.authorizeAddress_default_preserves hAuth).1
      have hPrevCl : sPrev.classic = state.classic := hPrevCl1.trans hAuthCl
      have hPrevSacValAt : ∀ dur k, dur ≠ .temporary →
          Host.Storage.valueAt sPrev.store ⟨sacId, dur, k⟩ =
            Host.Storage.valueAt state.store ⟨sacId, dur, k⟩ := by
        intro dur k hDur
        rw [hPrevValPres]
        unfold Host.Storage.valueAt
        rw [LedgerState.authorizeAddress_preserves_non_nonce_slots hAuth
          ⟨sacId, dur, k⟩ (fun key hEq => hDur (congrArg Host.Storage.Slot.durability hEq))]
      have hAssetPrev : SacMetadata.asset (sacContext vaultCtx sacId).storage sPrev.store =
          .ok asset := by
        have hValEq := hPrevSacValAt .instance SacMetadata.assetKey (by intro h; cases h)
        unfold SacMetadata.asset SacMetadata.read Host.Storage.getContractData at hAsset ⊢
        obtain ⟨raw, hGet, hDec⟩ := successfulBind hAsset
        have hGetRaw := SacContractBalance.mapError_eq_ok hGet
        cases hEnf : Host.Storage.enforce (sacContext vaultCtx sacId).storage
            ((sacContext vaultCtx sacId).storage.slot .instance SacMetadata.assetKey) .readOnly with
        | error _ => simp [hEnf, Bind.bind, Except.bind] at hGetRaw
        | ok _ =>
          simp only [hEnf, Bind.bind, Except.bind] at hGetRaw ⊢
          cases hValSt : Host.Storage.valueAt state.store
              ((sacContext vaultCtx sacId).storage.slot .instance SacMetadata.assetKey) with
          | none => simp [hValSt] at hGetRaw
          | some r =>
            simp only [hValSt, Pure.pure, Except.pure, Except.ok.injEq] at hGetRaw
            subst r
            have hValSPrev : Host.Storage.valueAt sPrev.store
                ((sacContext vaultCtx sacId).storage.slot .instance SacMetadata.assetKey) =
                some raw := by
              change Host.Storage.valueAt sPrev.store ⟨sacId, .instance, SacMetadata.assetKey⟩ = _
              rw [hValEq]; exact hValSt
            simp [hValSPrev, hDec, Except.mapError, Pure.pure, Except.pure]
      obtain ⟨_, _, hFromS1, hVaultS1, _⟩ :=
        sacTransferIn_balance_conservation hTrIn hAssetPrev notVaultSelf notIssuer
      have hSacBalPrevEq : ∀ who, sacBalOf sacId asset sPrev who = sacBalOf sacId asset state who := by
        intro who
        cases who with
        | account aid => simp [sacBalOf, hPrevCl]
        | contract cid =>
          simp only [sacBalOf, sacContractBalOf]
          rw [hPrevSacValAt .persistent (SacContractBalance.key cid) (by intro h; cases h)]
      have hSacBalDepEqS1 : ∀ who, sacBalOf sacId asset sDep who = sacBalOf sacId asset s1 who := by
        intro who
        cases who with
        | account aid => simp [sacBalOf, hClDep]
        | contract cid =>
          exact sacContractBalOf_congr (hSacSlotsDep ⟨sacId, .persistent, SacContractBalance.key cid⟩ rfl)
      have hFromFinal : sacBalOf sacId asset (emitDeposit vaultCtx sDep operator fromAddr receiver assets shPrev)
          fromAddr = sacBalOf sacId asset state fromAddr - assets := by
        have hEm : sacBalOf sacId asset (emitDeposit vaultCtx sDep operator fromAddr receiver assets shPrev)
            fromAddr = sacBalOf sacId asset sDep fromAddr := by cases fromAddr <;> rfl
        rw [hEm, hSacBalDepEqS1, hFromS1, hSacBalPrevEq]
      have hVaultFinal : sacBalOf sacId asset (emitDeposit vaultCtx sDep operator fromAddr receiver assets shPrev)
          (.contract vaultCtx.contractId) =
          sacBalOf sacId asset state (.contract vaultCtx.contractId) + assets := by
        change sacBalOf sacId asset sDep (.contract vaultCtx.contractId) = _
        rw [hSacBalDepEqS1, hVaultS1, hSacBalPrevEq]
      have hVaultBalPrevEq : ∀ who,
          FungibleToken.balOf vaultCtx.contractId sPrev.store who =
            FungibleToken.balOf vaultCtx.contractId state.store who := by
        intro who
        have h1 : FungibleToken.balOf vaultCtx.contractId sPrev.store who =
            FungibleToken.balOf vaultCtx.contractId sAuth.store who :=
          FungibleToken.balOf_congr
            (checkedConvertToShares_preserves_vault_slots hPrev _ rfl).1
        have h2 : FungibleToken.balOf vaultCtx.contractId sAuth.store who =
            FungibleToken.balOf vaultCtx.contractId state.store who :=
          (FungibleToken.authorizeAddress_preserves_token_projections hAuth).1 who
        exact h1.trans h2
      have hVaultSupPrevEq : FungibleToken.supplyOf vaultCtx.contractId sPrev.store =
          FungibleToken.supplyOf vaultCtx.contractId state.store := by
        have h1 : FungibleToken.supplyOf vaultCtx.contractId sPrev.store =
            FungibleToken.supplyOf vaultCtx.contractId sAuth.store :=
          FungibleToken.supplyOf_congr
            (checkedConvertToShares_preserves_vault_slots hPrev _ rfl).1
        have h2 : FungibleToken.supplyOf vaultCtx.contractId sAuth.store =
            FungibleToken.supplyOf vaultCtx.contractId state.store :=
          (FungibleToken.authorizeAddress_preserves_token_projections hAuth).2.1
        exact h1.trans h2
      have hConsFinal :
          sacBalOf sacId asset (emitDeposit vaultCtx sDep operator fromAddr receiver assets shPrev)
            fromAddr +
          sacBalOf sacId asset (emitDeposit vaultCtx sDep operator fromAddr receiver assets shPrev)
            (.contract vaultCtx.contractId) =
          sacBalOf sacId asset state fromAddr +
          sacBalOf sacId asset state (.contract vaultCtx.contractId) := by omega
      dsimp [emitDeposit] at hFromFinal hVaultFinal hConsFinal ⊢
      exact ⟨hANonneg, hSNonneg, hSacNeVault, hFromFinal, hVaultFinal, hConsFinal,
        by rw [hBalRecDep, hVaultBalPrevEq],
        fun other hNe => (hBalOtherDep other hNe).trans (hVaultBalPrevEq other),
        by rw [hSupDep, hVaultSupPrevEq], hBoundDep⟩

/-! ## End-to-End Concrete Non-Vacuity Witness -/

private def wVaultId : Auth.ContractId := BitVec.ofNat 256 0x7001
private def wSacId : Auth.ContractId := BitVec.ofNat 256 0x7002
private def wAliceId : BitVec 256 := BitVec.ofNat 256 0xA11CE

private def wAlice : StellarAsset.Address := .account wAliceId
private def wVaultAddr : StellarAsset.Address := .contract wVaultId
private def wSacAddr : StellarAsset.Address := .contract wSacId

private def wVaultCtx : LedgerState.Context :=
  { storage := ⟨wVaultId, fun _ => some .readWrite, 100, 100⟩
    time := { sequence := 100, maxLiveUntil := 1000000 }
    source := wAliceId
    ttlContext := ⟨(), fun _ => some .readWrite, 100, 100⟩
    classic := some { footprint := fun _ => some .readWrite, baseReserve := 0, sequence := 100 } }

private def wInitStore : LedgerState.Store
  | ⟨c, .instance, .vector [.symbol tag]⟩ =>
    if c == wSacId && tag == "AssetInfo".toUTF8 then
      some ⟨SacMetadata.encodeAsset .native, none⟩
    else none
  | ⟨c, .instance, .symbol tag⟩ =>
    if c == wSacId && tag == "METADATA".toUTF8 then
      some ⟨SacMetadata.encodeText (SacMetadata.text .native), none⟩
    else none
  | _ => none

private def wInitTtl : ContractTtl.State
  | ⟨(), .persistent, .instance cid⟩ =>
    if cid == wSacId then some ⟨.instance .stellarAsset, some 500000⟩ else none
  | _ => none

private def wInitClassic : SacClassic.State :=
  { accounts := fun id => if id = wAliceId then some { balance := 1000 } else none }

private def wDepRoot : Auth.Invocation RuntimeVal := ⟨wVaultId, "capped_deposit", []⟩
private def wSacDepInv : Auth.Invocation RuntimeVal :=
  ⟨wSacId, "transfer", [wAlice.value, wVaultAddr.value, StellarAsset.intValue 100]⟩
private def wDepGrant : Auth.Tree RuntimeVal := .node wDepRoot [.node wSacDepInv []]

private def wWdrRoot : Auth.Invocation RuntimeVal := ⟨wVaultId, "withdraw", []⟩
private def wWdrGrant : Auth.Tree RuntimeVal := .node wWdrRoot []

private def wInitState : LedgerState.State :=
  { store := wInitStore
    auth := SourceAccountAuth.State.start wAliceId wDepRoot [wDepGrant]
    contractTtl := wInitTtl
    events := #[]
    classic := wInitClassic }

/-- Concrete end-to-end non-vacuity witness executing `setAsset`, `setDecimalsOffset` (`offset = 3`),
`FungibleToken.setCap` (`cap = 1,000,000`), `cappedDeposit` (`100` XLM → `100,000` vault shares),
and `withdraw` (`40` XLM ← `40,000` vault shares burned via direct contract-invoker auth),
proving exact post-state XLM conservation (`940 + 60 = 1000`) and vault share supply (`60,000`). -/
theorem fungibleVault_end_to_end_witness :
    ∃ s1 s2 s3 s4 s5,
      setAsset wVaultCtx wInitState wSacAddr = .ok s1 ∧
      setDecimalsOffset wVaultCtx s1 3 = .ok s2 ∧
      FungibleToken.setCap wVaultCtx s2 1000000 = .ok s3 ∧
      cappedDeposit wVaultCtx s3 100 wAlice wAlice wAlice = .ok (100000, s4) ∧
      withdraw wVaultCtx
        { s4 with auth := SourceAccountAuth.State.start wAliceId wWdrRoot [wWdrGrant] }
        40 wAlice wAlice wAlice = .ok (40000, s5) ∧
      sacBalOf wSacId .native s5 wAlice = 940 ∧
      sacBalOf wSacId .native s5 wVaultAddr = 60 ∧
      sacBalOf wSacId .native s5 wAlice + sacBalOf wSacId .native s5 wVaultAddr = 1000 ∧
      FungibleToken.balOf wVaultCtx.contractId s5.store wAlice = 60000 ∧
      FungibleToken.supplyOf wVaultCtx.contractId s5.store = 60000 := by
  let sacCtx := sacContext wVaultCtx wSacId
  have f1000000 : FitsI128 1000000 := by decide
  have f100000 : FitsI128 100000 := by decide
  have f60000 : FitsI128 60000 := by decide
  have f40000 : FitsI128 40000 := by decide
  have f100 : FitsI128 100 := by decide
  have f60 : FitsI128 60 := by decide
  have hTtlPers : wVaultCtx.storage.ttlForNewEntry .persistent = some 100 := rfl
  have hTtlInst : wVaultCtx.storage.ttlForNewEntry .instance = none := rfl
  have hSacTtlPers : sacCtx.storage.ttlForNewEntry .persistent = some 100 := rfl
  have hEnfV : ∀ slot, Host.Storage.enforce wVaultCtx.storage slot .readOnly = .ok () ∧
      Host.Storage.enforce wVaultCtx.storage slot .readWrite = .ok () := by
    intro slot; simp [wVaultCtx, Host.Storage.enforce, Host.Storage.Access.permits]
  have hEnfS : ∀ slot, Host.Storage.enforce sacCtx.storage slot .readOnly = .ok () ∧
      Host.Storage.enforce sacCtx.storage slot .readWrite = .ok () := by
    intro slot; simp [sacCtx, sacContext, wVaultCtx, Host.Storage.enforce, Host.Storage.Access.permits]
  -- Distinctness helpers between vault slots and SAC slots
  have hVNeS : ∀ d1 k1 d2 k2,
      wVaultCtx.storage.slot d1 k1 ≠ sacCtx.storage.slot d2 k2 := by
    intro d1 k1 d2 k2 h
    have hc := congrArg Host.Storage.Slot.contract h
    simp [Host.Storage.Context.slot, wVaultCtx, sacCtx, sacContext, wVaultId, wSacId] at hc
  have hPersNeInstV : ∀ kp ki,
      wVaultCtx.storage.slot .persistent kp ≠ wVaultCtx.storage.slot .instance ki := by
    intro _ _ h; cases congrArg Host.Storage.Slot.durability h
  have hPersNeInstS : ∀ kp ki,
      sacCtx.storage.slot .persistent kp ≠ sacCtx.storage.slot .instance ki := by
    intro _ _ h; cases congrArg Host.Storage.Slot.durability h
  have hAssetNeOff : wVaultCtx.storage.slot .instance assetAddressKey ≠
      wVaultCtx.storage.slot .instance virtualDecimalsOffsetKey := by
    intro h; exact assetAddressKey_ne_virtualDecimalsOffsetKey (congrArg Host.Storage.Slot.key h)
  have hAssetNeCap : wVaultCtx.storage.slot .instance assetAddressKey ≠
      wVaultCtx.storage.slot .instance FungibleToken.capKey := by
    intro h; exact assetAddressKey_ne_capKey (congrArg Host.Storage.Slot.key h)
  have hOffNeCap : wVaultCtx.storage.slot .instance virtualDecimalsOffsetKey ≠
      wVaultCtx.storage.slot .instance FungibleToken.capKey := by
    intro h; exact virtualDecimalsOffsetKey_ne_capKey (congrArg Host.Storage.Slot.key h)
  have hSupNeBalA : wVaultCtx.storage.slot .persistent (FungibleToken.balanceKey wAlice) ≠
      wVaultCtx.storage.slot .persistent FungibleToken.totalSupplyKey := by
    intro h; exact FungibleToken.balanceKey_ne_totalSupplyKey wAlice (congrArg Host.Storage.Slot.key h)
  -- Step 1..3: `setAsset`, `setDecimalsOffset 3`, `setCap 1_000_000`
  let s1Store := Host.Storage.updateSlot wInitStore
    (wVaultCtx.storage.slot .instance assetAddressKey) (some ⟨wSacAddr.value, none⟩)
  let s1 : LedgerState.State := { wInitState with store := s1Store }
  have hs1Ok : setAsset wVaultCtx wInitState wSacAddr = .ok s1 := by
    have hInitNone : wInitStore (wVaultCtx.storage.slot .instance assetAddressKey) = none := rfl
    simp [setAsset, wInitState, s1, s1Store, SDK.Storage.has_spec, SDK.Storage.set_spec,
      Host.Storage.has_contract_data_spec, Host.Storage.put_contract_data_spec,
      (hEnfV _).1, (hEnfV _).2, assetAddressCodec, Host.Storage.valueAt, hInitNone, hTtlInst,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, Except.mapError]
  let s2Store := Host.Storage.updateSlot s1Store
    (wVaultCtx.storage.slot .instance virtualDecimalsOffsetKey) (some ⟨encodeU32 3, none⟩)
  let s2 : LedgerState.State := { s1 with store := s2Store }
  have hs2Ok : setDecimalsOffset wVaultCtx s1 3 = .ok s2 := by
    have hOffNone : s1Store (wVaultCtx.storage.slot .instance virtualDecimalsOffsetKey) = none := by
      dsimp only [s1Store]; rw [Host.Storage.update_slot_other _ _ _ _ hAssetNeOff.symm]; rfl
    have hNotEx : ¬(MAX_DECIMALS_OFFSET < (3 : UInt32)) := by decide
    simp [setDecimalsOffset, hNotEx, s1, s2, s2Store, SDK.Storage.has_spec, SDK.Storage.set_spec,
      Host.Storage.has_contract_data_spec, Host.Storage.put_contract_data_spec,
      (hEnfV _).1, (hEnfV _).2, decimalsOffsetCodec, Host.Storage.valueAt, hOffNone, hTtlInst,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.map, Except.mapError]
  let s3Store := Host.Storage.updateSlot s2Store
    (wVaultCtx.storage.slot .instance FungibleToken.capKey)
    (some ⟨encodeI128 1000000, none⟩)
  let s3 : LedgerState.State := { s2 with store := s3Store }
  have hs3Ok : FungibleToken.setCap wVaultCtx s2 1000000 = .ok s3 := by
    have hCapNone : s2Store (wVaultCtx.storage.slot .instance FungibleToken.capKey) = none := by
      dsimp only [s2Store, s1Store]
      rw [Host.Storage.update_slot_other _ _ _ _ hOffNeCap.symm,
        Host.Storage.update_slot_other _ _ _ _ hAssetNeCap.symm]; rfl
    simp [FungibleToken.setCap, f1000000, s2, s3, s3Store, SDK.Storage.set_spec,
      Host.Storage.put_contract_data_spec, (hEnfV _).2, FungibleToken.capCodec,
      hCapNone, hTtlInst, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
  -- Useful slot lookups on `s3Store`
  have hs3Asset : s3Store (wVaultCtx.storage.slot .instance assetAddressKey) =
      some ⟨wSacAddr.value, none⟩ := by
    dsimp only [s3Store, s2Store, s1Store]
    rw [Host.Storage.update_slot_other _ _ _ _ hAssetNeCap,
      Host.Storage.update_slot_other _ _ _ _ hAssetNeOff,
      Host.Storage.update_slot_same]
  have hs3Off : s3Store (wVaultCtx.storage.slot .instance virtualDecimalsOffsetKey) =
      some ⟨encodeU32 3, none⟩ := by
    dsimp only [s3Store, s2Store]
    rw [Host.Storage.update_slot_other _ _ _ _ hOffNeCap, Host.Storage.update_slot_same]
  have hs3Cap : s3Store (wVaultCtx.storage.slot .instance FungibleToken.capKey) =
      some ⟨encodeI128 1000000, none⟩ := by
    dsimp only [s3Store]; rw [Host.Storage.update_slot_same]
  have hs3PersV : ∀ k, s3Store (wVaultCtx.storage.slot .persistent k) = none := by
    intro k
    dsimp only [s3Store, s2Store, s1Store]
    rw [Host.Storage.update_slot_other _ _ _ _ (hPersNeInstV _ _),
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInstV _ _),
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInstV _ _)]; rfl
  have hs3Sac : ∀ d k, s3Store (sacCtx.storage.slot d k) = wInitStore (sacCtx.storage.slot d k) := by
    intro d k
    dsimp only [s3Store, s2Store, s1Store]
    rw [Host.Storage.update_slot_other _ _ _ _ (hVNeS _ _ _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hVNeS _ _ _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hVNeS _ _ _ _).symm]
  -- `StellarAsset.extend sacCtx` preserves `wSacId` instance TTL `500000`
  have hSacExtend : ∀ (st : LedgerState.State),
      st.contractTtl (ContractTtl.slot (.instance wSacId)) =
        some ⟨.instance .stellarAsset, some 500000⟩ →
      StellarAsset.extend sacCtx st =
        .ok { st with contractTtl := LedgerState.effectiveReferences st.store st.contractTtl } ∧
      ({ st with contractTtl := LedgerState.effectiveReferences st.store st.contractTtl } :
        LedgerState.State).contractTtl (ContractTtl.slot (.instance wSacId)) =
        some ⟨.instance .stellarAsset, some 500000⟩ := by
    intro st hTtl
    let refs := LedgerState.effectiveReferences st.store st.contractTtl
    have hRefsInst : refs (ContractTtl.slot (.instance wSacId)) =
        some ⟨.instance .stellarAsset, some 500000⟩ := hTtl
    have hEnfTR : Host.Storage.enforce sacCtx.ttlContext
        (ContractTtl.slot (.instance wSacId)) .readOnly = .ok () := rfl
    have hSlotEq : sacCtx.ttlContext.slot .persistent (.instance sacCtx.contractId) =
        ContractTtl.slot (.instance wSacId) := rfl
    have hPrep : Host.Storage.prepareTtl sacCtx.ttlContext refs sacCtx.time
        (sacCtx.ttlContext.slot .persistent (.instance sacCtx.contractId)) (7 * 17280) =
        .ok ⟨.instance .stellarAsset, 500000⟩ := by
      rw [hSlotEq]
      simp [Host.Storage.prepareTtl, hEnfTR, hRefsInst]
      rfl
    have hExtI : ContractTtl.extendInstance sacCtx.ttlContext refs sacCtx.time sacCtx.contractId
        (6 * 17280) (7 * 17280) = .ok refs := by
      rw [ContractTtl.extend_instance_spec, Host.Storage.extend_contract_data_ttl_spec]
      have hOrd : ¬((7 * 17280 : UInt32).toNat < (6 * 17280 : UInt32).toNat) := by decide
      have hRem : ¬((⟨.instance .stellarAsset, 500000⟩ :
          Host.Storage.TtlEntry ContractTtl.Payload).remaining sacCtx.time ≤
          (6 * 17280 : UInt32).toNat) := by decide
      simp only [reduceCtorEq, ↓reduceIte, hOrd, hPrep, hRem, Except.map, Except.mapError]
    have hLoad : ContractTtl.loadInstance sacCtx.ttlContext refs sacCtx.contractId =
        .ok .stellarAsset :=
      ContractTtl.load_instance_present sacCtx.ttlContext refs wSacId .stellarAsset
        (some 500000) hEnfTR hRefsInst
    have hExtC : ContractTtl.extendCode sacCtx.ttlContext refs sacCtx.time sacCtx.contractId
        (6 * 17280) (7 * 17280) = .ok refs := by
      simp [ContractTtl.extendCode, ContractTtl.extendExecutable, hLoad,
        Bind.bind, Except.bind, Pure.pure, Except.pure]
    refine ⟨?_, hRefsInst⟩
    unfold StellarAsset.extend ContractTtl.extendBoth
    change (do
      let lifecycle ← (do
        let afterInstance ← ContractTtl.extendInstance sacCtx.ttlContext refs sacCtx.time
          sacCtx.contractId (6 * 17280) (7 * 17280)
        ContractTtl.extendCode sacCtx.ttlContext afterInstance sacCtx.time
          sacCtx.contractId (6 * 17280) (7 * 17280)).mapError HostError.ofContractTtlError
      return { st with contractTtl := lifecycle }) = .ok { st with contractTtl := refs }
    rw [hExtI]
    simp only [Bind.bind, Except.bind]
    rw [hExtC]
    rfl
  -- Reusable read helpers for any state preserving the vault/SAC `.instance` slots
  let bSlot := sacCtx.storage.slot .persistent (SacContractBalance.key wVaultId)
  let supSlot := wVaultCtx.storage.slot .persistent FungibleToken.totalSupplyKey
  let balASlot := wVaultCtx.storage.slot .persistent (FungibleToken.balanceKey wAlice)
  have hSacNeVault : wSacId ≠ wVaultCtx.contractId := by decide
  have hQuerySacOf : ∀ (st : LedgerState.State),
      st.store (wVaultCtx.storage.slot .instance assetAddressKey) = some ⟨wSacAddr.value, none⟩ →
      querySacId wVaultCtx st = .ok wSacId := by
    intro st hA
    simp [querySacId, queryAsset, SDK.Storage.get_spec, (hEnfV _).1, assetAddressCodec,
      Host.Storage.valueAt, hA, wSacAddr,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
    rfl
  have hGetOffOf : ∀ (st : LedgerState.State),
      st.store (wVaultCtx.storage.slot .instance virtualDecimalsOffsetKey) =
        some ⟨encodeU32 3, none⟩ →
      getDecimalsOffset wVaultCtx st = .ok 3 := by
    intro st hO
    simp [getDecimalsOffset, SDK.Storage.get_spec, (hEnfV _).1, decimalsOffsetCodec,
      Host.Storage.valueAt, hO, decodeU32_encodeU32,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
    rfl
  have hQueryCapOf : ∀ (st : LedgerState.State),
      st.store (wVaultCtx.storage.slot .instance FungibleToken.capKey) =
        some ⟨encodeI128 1000000, none⟩ →
      FungibleToken.queryCap wVaultCtx st = .ok 1000000 := by
    intro st hC
    simp [FungibleToken.queryCap, SDK.Storage.get_spec, (hEnfV _).1, FungibleToken.capCodec,
      Host.Storage.valueAt, hC, FungibleToken.decodeSigned128_encodeI128 1000000 f1000000,
      Except.mapError]
    rfl
  have hSacMetaOf : ∀ (stStore : LedgerState.Store),
      (∀ k, stStore (sacCtx.storage.slot .instance k) =
        wInitStore (sacCtx.storage.slot .instance k)) →
      SacMetadata.asset sacCtx.storage stStore = .ok .native ∧
      SacMetadata.metadata sacCtx.storage stStore = .ok (SacMetadata.text .native) := by
    intro stStore hInst
    have hAInit : SacMetadata.asset sacCtx.storage wInitStore = .ok .native := rfl
    have hMInit : SacMetadata.metadata sacCtx.storage wInitStore =
        .ok (SacMetadata.text .native) := rfl
    constructor
    · rw [show SacMetadata.asset sacCtx.storage stStore =
          SacMetadata.asset sacCtx.storage wInitStore by
        simp [SacMetadata.asset, SacMetadata.read, Host.Storage.getContractData,
          Host.Storage.valueAt, hInst]]
      exact hAInit
    · rw [show SacMetadata.metadata sacCtx.storage stStore =
          SacMetadata.metadata sacCtx.storage wInitStore by
        simp [SacMetadata.metadata, SacMetadata.read, Host.Storage.getContractData,
          Host.Storage.valueAt, hInst]]
      exact hMInit
  have hSupZeroOf : ∀ (st : LedgerState.State),
      st.store supSlot = none → FungibleToken.totalSupply wVaultCtx st = .ok 0 := by
    intro st hNone
    simp [FungibleToken.totalSupply, SDK.Storage.get_spec, (hEnfV _).1,
      FungibleToken.totalSupplyCodec, Host.Storage.valueAt, supSlot, hNone]
    rfl
  have hSup100kOf : ∀ (st : LedgerState.State),
      st.store supSlot = some ⟨encodeI128 100000, some 100⟩ →
      FungibleToken.totalSupply wVaultCtx st = .ok 100000 := by
    intro st hSome
    simp [FungibleToken.totalSupply, SDK.Storage.get_spec, (hEnfV _).1,
      FungibleToken.totalSupplyCodec, Host.Storage.valueAt, supSlot, hSome,
      FungibleToken.decodeSigned128_encodeI128 100000 f100000]
    rfl
  have hBalZeroOf : ∀ (st : LedgerState.State),
      st.store balASlot = none → FungibleToken.balance wVaultCtx st wAlice = .ok 0 := by
    intro st hNone
    simp [FungibleToken.balance, SDK.Storage.get_spec, (hEnfV _).1,
      FungibleToken.balanceCodec, Host.Storage.valueAt, balASlot, hNone]
    rfl
  have hBal100kOf : ∀ (st : LedgerState.State),
      st.store balASlot = some ⟨encodeI128 100000, some 100⟩ →
      FungibleToken.balance wVaultCtx st wAlice = .ok 100000 := by
    intro st hSome
    simp [FungibleToken.balance, SDK.Storage.get_spec, (hEnfV _).1,
      FungibleToken.balanceCodec, Host.Storage.valueAt, balASlot, hSome,
      FungibleToken.decodeSigned128_encodeI128 100000 f100000]
    rfl
  -- `SacContractBalance` transitions along `s3Store -> sDepSacStore -> ... -> s5Store`
  have hFitsSac100 : SacContractBalance.Fits 100 := by decide
  have hFitsSac60 : SacContractBalance.Fits 60 := by decide
  have hSacOrd : ¬(SacContractBalance.balanceExtension.toNat <
      SacContractBalance.balanceThreshold.toNat) := by decide
  have hs3BSlot : s3Store bSlot = none := by
    dsimp only [bSlot]; rw [hs3Sac]; rfl
  have hSacBal0 : SacContractBalance.balance sacCtx.storage sacCtx.time s3Store wVaultId =
      .ok (0, s3Store) := by
    apply SacContractBalance.balance_missing
    simp [SacContractBalance.readRaw, SacContractBalance.readLedgerSlot, bSlot,
      (hEnfS _).1, Host.Storage.valueAt, hs3BSlot,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
  let sDepSacStore := Host.Storage.updateSlot s3Store bSlot
    (some ⟨SacContractBalance.encode ⟨100, true, false⟩, some 518500⟩)
  let sDepSupStore := Host.Storage.updateSlot sDepSacStore supSlot
    (some ⟨encodeI128 100000, some 100⟩)
  let s4Store := Host.Storage.updateSlot sDepSupStore balASlot
    (some ⟨encodeI128 100000, some 100⟩)
  -- `s4Store` slot lookups
  have hs4Asset : s4Store (wVaultCtx.storage.slot .instance assetAddressKey) =
      some ⟨wSacAddr.value, none⟩ := by
    dsimp only [s4Store, sDepSupStore, sDepSacStore, balASlot, supSlot, bSlot]
    rw [Host.Storage.update_slot_other _ _ _ _ (hPersNeInstV _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInstV _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hVNeS _ _ _ _), hs3Asset]
  have hs4Off : s4Store (wVaultCtx.storage.slot .instance virtualDecimalsOffsetKey) =
      some ⟨encodeU32 3, none⟩ := by
    dsimp only [s4Store, sDepSupStore, sDepSacStore, balASlot, supSlot, bSlot]
    rw [Host.Storage.update_slot_other _ _ _ _ (hPersNeInstV _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInstV _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hVNeS _ _ _ _), hs3Off]
  have hs4Sup : s4Store supSlot = some ⟨encodeI128 100000, some 100⟩ := by
    dsimp only [s4Store, sDepSupStore, balASlot, supSlot]
    rw [Host.Storage.update_slot_other _ _ _ _ hSupNeBalA.symm, Host.Storage.update_slot_same]
  have hs4BalA : s4Store balASlot = some ⟨encodeI128 100000, some 100⟩ := by
    dsimp only [s4Store]; rw [Host.Storage.update_slot_same]
  have hs4BSlot : s4Store bSlot =
      some ⟨SacContractBalance.encode ⟨100, true, false⟩, some 518500⟩ := by
    dsimp only [s4Store, sDepSupStore, sDepSacStore, balASlot, supSlot, bSlot]
    rw [Host.Storage.update_slot_other _ _ _ _ (hVNeS _ _ _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hVNeS _ _ _ _).symm,
      Host.Storage.update_slot_same]
  have hSacBal100 : SacContractBalance.balance sacCtx.storage sacCtx.time s4Store wVaultId =
      .ok (100, s4Store) := by
    have hPrep100 : Host.Storage.prepareTtl sacCtx.storage s4Store sacCtx.time bSlot
        SacContractBalance.balanceExtension =
        .ok ⟨SacContractBalance.encode ⟨100, true, false⟩, 518500⟩ := by
      have hNotOld : ¬((518500 : UInt32).toNat < sacCtx.time.sequence.toNat) := by decide
      simp only [Host.Storage.prepareTtl, (hEnfS bSlot).1, hs4BSlot, hNotOld, ↓reduceIte]
      rfl
    have hExt100 : SacContractBalance.extend sacCtx.storage sacCtx.time s4Store wVaultId =
        .ok s4Store := by
      unfold SacContractBalance.extend; rw [Host.Storage.extend_contract_data_ttl_spec]
      have hRem : ¬((⟨SacContractBalance.encode ⟨100, true, false⟩, 518500⟩ :
          Host.Storage.TtlEntry RuntimeVal).remaining sacCtx.time ≤
          SacContractBalance.balanceThreshold.toNat) := by decide
      simp [bSlot, hSacOrd, hPrep100, hRem, Except.map, Except.mapError]
    have hRR100 : SacContractBalance.readRaw sacCtx.storage s4Store wVaultId =
        .ok (some (SacContractBalance.encode ⟨100, true, false⟩)) := by
      simp [SacContractBalance.readRaw, SacContractBalance.readLedgerSlot, bSlot, (hEnfS _).1,
        Host.Storage.valueAt, hs4BSlot,
        Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
    exact SacContractBalance.balance_present sacCtx.storage sacCtx.time s4Store s4Store wVaultId _
      ⟨100, true, false⟩ hRR100 (SacContractBalance.decode_encode ⟨100, true, false⟩ hFitsSac100)
      hExt100
  -- `totalAssets` evaluation helper for single-root-frame states (with `invokerTrackers = []`)
  have hTotalAssetsOf : ∀ (st : LedgerState.State) (amt : Int),
      st.signedAuthorization = none →
      LedgerState.checkReentry .prohibited st.activeFrames wSacId = .ok () →
      (st.auth.pushFrame ⟨wSacId, "balance", [wVaultAddr.value]⟩).popFrame = st.auth →
      st.store (wVaultCtx.storage.slot .instance assetAddressKey) = some ⟨wSacAddr.value, none⟩ →
      st.contractTtl (ContractTtl.slot (.instance wSacId)) =
        some ⟨.instance .stellarAsset, some 500000⟩ →
      SacContractBalance.balance sacCtx.storage sacCtx.time st.store wVaultId =
        .ok (amt, st.store) →
      totalAssets wVaultCtx st =
        .ok (amt, { st with contractTtl := LedgerState.effectiveReferences st.store st.contractTtl }) ∧
      ({ st with contractTtl := LedgerState.effectiveReferences st.store st.contractTtl } :
        LedgerState.State).contractTtl (ContractTtl.slot (.instance wSacId)) =
        some ⟨.instance .stellarAsset, some 500000⟩ := by
    intro st amt hNoSa hRe hPopAuth hA hTtl hBalSt
    have hQSac := hQuerySacOf st hA
    let pushed := LedgerState.pushAuthFrame ⟨wSacId, "balance", [wVaultAddr.value]⟩ st
    obtain ⟨hExtP, hTtlNext⟩ := hSacExtend pushed hTtl
    have hBalP : StellarAsset.balance sacCtx pushed wVaultAddr =
        .ok (amt, { pushed with
          contractTtl := LedgerState.effectiveReferences st.store st.contractTtl }) := by
      have hRaw : StellarAsset.rawBalance sacCtx
          { pushed with contractTtl := LedgerState.effectiveReferences pushed.store pushed.contractTtl }
          wVaultAddr =
          .ok (amt, { pushed with
            contractTtl := LedgerState.effectiveReferences st.store st.contractTtl }) := by
        simp [StellarAsset.rawBalance, wVaultAddr, pushed, LedgerState.pushAuthFrame,
          hBalSt, Except.map]
      simp [StellarAsset.balance, hExtP, hRaw, Bind.bind, Except.bind]
    refine ⟨?_, hTtlNext⟩
    unfold totalAssets callSac
    have hPopEq : LedgerState.popAuthFrame
        { pushed with contractTtl := LedgerState.effectiveReferences st.store st.contractTtl } =
        { st with contractTtl := LedgerState.effectiveReferences st.store st.contractTtl } := by
      simp [LedgerState.popAuthFrame, pushed, LedgerState.pushAuthFrame, hNoSa, hPopAuth]
    have hCidEq : wVaultCtx.contractId = wVaultId := rfl
    simp only [hQSac, hSacNeVault, ↓reduceIte, hRe, Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [hCidEq]
    dsimp only [sacCtx, wVaultAddr, pushed] at hBalP hPopEq
    rw [hBalP]
    simp only [hPopEq]
  -- Step 4: `cappedDeposit wVaultCtx s3 100 wAlice wAlice wAlice = .ok (100000, s4)`
  have hs3Ttl : s3.contractTtl (ContractTtl.slot (.instance wSacId)) =
      some ⟨.instance .stellarAsset, some 500000⟩ := rfl
  obtain ⟨hTA_s3, hTtl_p1⟩ := hTotalAssetsOf s3 0 rfl rfl rfl hs3Asset hs3Ttl hSacBal0
  let s3p1 : LedgerState.State :=
    { s3 with contractTtl := LedgerState.effectiveReferences s3.store s3.contractTtl }
  have hPrev1 : previewDepositState wVaultCtx s3 100 = .ok (100000, s3p1) := by
    have hOff := hGetOffOf s3 hs3Off
    have hSup := hSupZeroOf s3 (hs3PersV FungibleToken.totalSupplyKey)
    have hCalc : previewDeposit 0 0 3 100 = 100000 := by decide
    have hF_ES : FitsI128 (effectiveSupply 0 3) := by decide
    have hF_EA : FitsI128 (effectiveAssets 0) := by decide
    unfold previewDepositState checkedConvertToShares
    simp [hOff, hSup, hF_ES, hTA_s3, hF_EA, hCalc, f100000, s3p1, MAX_DECIMALS_OFFSET,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hSup_p1 : FungibleToken.totalSupply wVaultCtx s3p1 = .ok 0 :=
    hSupZeroOf s3p1 (hs3PersV FungibleToken.totalSupplyKey)
  have hCapOk_p1 : FungibleToken.checkCap wVaultCtx s3p1 100000 0 = .ok () := by
    have hQC := hQueryCapOf s3p1 hs3Cap
    simp [FungibleToken.checkCap, hQC, f100000,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  -- Root authorization for `deposit`
  let authDep1 : SourceAccountAuth.State :=
    { source := wAliceId
      frames := [wDepRoot]
      trackers := [{ root := wDepGrant, frames := [{ invocation := wDepRoot, matched := some [] }],
                     consumed := [[]] }]
      invokerTrackers := [] }
  have hAuthDepRoot : LedgerState.authorizeAddress wVaultCtx s3p1 wAlice.toStrKey =
      .ok { s3p1 with auth := authDep1 } := by
    have hSel : Auth.select wDepGrant [] none true wDepRoot = some [] :=
      (Auth.select_root_iff wDepGrant [] true wDepRoot).mpr ⟨rfl, by decide, rfl⟩
    have hSrc : SourceAccountAuth.authorize s3p1.auth wAliceId .current = .ok authDep1 := by
      have hS3Auth : s3p1.auth = SourceAccountAuth.State.start wAliceId wDepRoot [wDepGrant] := rfl
      rw [hS3Auth]
      simp [SourceAccountAuth.authorize, SourceAccountAuth.State.start,
        SourceAccountAuth.State.ofGrants, SourceAccountAuth.State.pushFrame,
        SourceAccountAuth.consumeFirst, SourceAccountAuth.allowNewRoot,
        SourceAccountAuth.blocksNewRoot, Auth.consumeFirst, Auth.Tracker.push,
        Auth.Tracker.extendMatch, Auth.nearestMatched, Auth.Invocation.withArgs, hSel]
      rfl
    have hNoSa : s3p1.signedAuthorization = none := rfl
    simp [LedgerState.authorizeAddress, hNoSa, wAlice, StellarAsset.Address.toStrKey,
      hSrc, Except.map, Except.mapError]
  let sAuthDep : LedgerState.State := { s3p1 with auth := authDep1 }
  obtain ⟨hTA_sAuthDep, hTtl_p2⟩ := hTotalAssetsOf sAuthDep 0 rfl rfl rfl hs3Asset hTtl_p1 hSacBal0
  let sPrevDep : LedgerState.State :=
    { sAuthDep with contractTtl := LedgerState.effectiveReferences sAuthDep.store sAuthDep.contractTtl }
  have hPrev2 : previewDepositState wVaultCtx sAuthDep 100 = .ok (100000, sPrevDep) := by
    have hOff := hGetOffOf sAuthDep hs3Off
    have hSup := hSupZeroOf sAuthDep (hs3PersV FungibleToken.totalSupplyKey)
    have hCalc : previewDeposit 0 0 3 100 = 100000 := by decide
    have hF_ES : FitsI128 (effectiveSupply 0 3) := by decide
    have hF_EA : FitsI128 (effectiveAssets 0) := by decide
    unfold previewDepositState checkedConvertToShares
    simp [hOff, hSup, hF_ES, hTA_sAuthDep, hF_EA, hCalc, f100000, sPrevDep, MAX_DECIMALS_OFFSET,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hMaxBound_p2 : maxMintUnderSupplyBoundState wVaultCtx sPrevDep =
      .ok (maxMintUnderSupplyBound 0 3) := by
    have hOff := hGetOffOf sPrevDep hs3Off
    have hSup := hSupZeroOf sPrevDep (hs3PersV FungibleToken.totalSupplyKey)
    simp [maxMintUnderSupplyBoundState, hOff, hSup, MAX_DECIMALS_OFFSET,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  -- Underlying SAC transfer (`100` XLM from `wAlice` to `wVaultAddr`) inside `depositInternal`
  obtain ⟨childPath, hSelChild⟩ := Auth.select_child_when_eligible
    (root := wDepGrant) (consumed := [[]]) (parent := []) (allowRoot := false)
    (request := wSacDepInv) (index := 0) (parentNode := wDepGrant) (child := .node wSacDepInv [])
    rfl rfl (by decide) rfl
  let pushedSacDep := LedgerState.pushAuthFrame wSacDepInv sPrevDep
  have hSacDepAuth : ∃ sChecked,
      StellarAsset.authorize pushedSacDep wAlice (some sacCtx) = .ok sChecked ∧
      sChecked.store = s3Store ∧
      sChecked.classic = wInitClassic ∧
      sChecked.signedAuthorization = none ∧
      sChecked.contractTtl (ContractTtl.slot (.instance wSacId)) =
        some ⟨.instance .stellarAsset, some 500000⟩ := by
    let authDep2 : SourceAccountAuth.State :=
      { source := wAliceId
        frames := [wSacDepInv, wDepRoot]
        trackers := [{ root := wDepGrant
                       frames := [{ invocation := wSacDepInv, matched := some childPath },
                                  { invocation := wDepRoot, matched := some [] }]
                       consumed := [childPath, []] }]
        invokerTrackers := [] }
    have hSrcChild : SourceAccountAuth.authorize (authDep1.pushFrame wSacDepInv)
        wAliceId .current = .ok authDep2 := by
      simp [SourceAccountAuth.authorize, authDep1, authDep2, SourceAccountAuth.State.pushFrame,
        SourceAccountAuth.consumeFirst, SourceAccountAuth.allowNewRoot,
        SourceAccountAuth.blocksNewRoot, Auth.consumeFirst, Auth.Tracker.push,
        Auth.Tracker.extendMatch, Auth.nearestMatched, Auth.Invocation.withArgs, hSelChild]
      rfl
    refine ⟨{ pushedSacDep with auth := authDep2 }, ?_, rfl, rfl, rfl, hTtl_p2⟩
    have hNoSa : pushedSacDep.signedAuthorization = none := rfl
    have hPAuth : pushedSacDep.auth = authDep1.pushFrame wSacDepInv := rfl
    simp [StellarAsset.authorize, LedgerState.authorizeAddressOpt,
      hNoSa, wAlice, StellarAsset.Address.toStrKey, hPAuth, hSrcChild,
      Except.map, Except.mapError]
  obtain ⟨sCheckedDep, hCheckedDepOk, hChkStore, hChkCl, hChkNoSa, hChkTtl⟩ := hSacDepAuth
  obtain ⟨hExtDepOk, hExtDepTtl⟩ := hSacExtend sCheckedDep hChkTtl
  let sLiveDep : LedgerState.State :=
    { sCheckedDep with
      contractTtl := LedgerState.effectiveReferences sCheckedDep.store sCheckedDep.contractTtl }
  obtain ⟨hSacAsset3, hSacMeta3⟩ := hSacMetaOf s3Store (hs3Sac .instance)
  have hSpendDep : StellarAsset.spend sacCtx sLiveDep wAlice 100 =
      .ok { sLiveDep with classic := wInitClassic.putAccount wAliceId { balance := 900 } } := by
    have hLiveAsset : SacMetadata.asset sacCtx.storage sLiveDep.store = .ok .native := by
      dsimp only [sLiveDep]; rw [hChkStore]; exact hSacAsset3
    have hLiveAcc : sLiveDep.classic.accounts wAliceId = some { balance := 1000 } := by
      dsimp only [sLiveDep]; rw [hChkCl]; rfl
    have hSp := StellarAsset.spend_native_existing sacCtx sLiveDep wAliceId { balance := 1000 }
      100 (0, SacClassic.maxI64) hLiveAsset (by decide) (by decide) rfl hLiveAcc rfl (by decide)
    have hResEq : { sLiveDep with
        classic := sLiveDep.classic.putAccount wAliceId { balance := 1000 - 100 } } =
        { sLiveDep with classic := wInitClassic.putAccount wAliceId { balance := 900 } } := by
      dsimp only [sLiveDep]; rw [hChkCl]; rfl
    exact hSp.trans (congrArg Except.ok hResEq)
  let sSpentDep : LedgerState.State :=
    { sLiveDep with classic := wInitClassic.putAccount wAliceId { balance := 900 } }
  have hReceiveDepStore : SacContractBalance.receive sacCtx.storage sacCtx.time s3Store wVaultId 100
      (fun _ => (SacMetadata.asset sacCtx.storage sSpentDep.store).bind fun a =>
        SacClassic.authRequired (StellarAsset.classicContext sacCtx) a sSpentDep.classic)
      (fun _ => (SacMetadata.asset sacCtx.storage sSpentDep.store).bind fun a =>
        SacClassic.clawbackEnabled (StellarAsset.classicContext sacCtx) a sSpentDep.classic) =
      .ok sDepSacStore := by
    have hSpentAsset : SacMetadata.asset sacCtx.storage sSpentDep.store = .ok .native := by
      dsimp only [sSpentDep, sLiveDep]; rw [hChkStore]; exact hSacAsset3
    have hAR : (SacMetadata.asset sacCtx.storage sSpentDep.store).bind (fun a =>
        SacClassic.authRequired (StellarAsset.classicContext sacCtx) a sSpentDep.classic) =
        .ok false := by
      rw [hSpentAsset]; rfl
    have hCE : (SacMetadata.asset sacCtx.storage sSpentDep.store).bind (fun a =>
        SacClassic.clawbackEnabled (StellarAsset.classicContext sacCtx) a sSpentDep.classic) =
        .ok false := by
      rw [hSpentAsset]; rfl
    have hRead0 : SacContractBalance.read sacCtx.storage s3Store wVaultId = .ok none := by
      simp [SacContractBalance.read, SacContractBalance.readRaw, SacContractBalance.readLedgerSlot,
        bSlot, (hEnfS _).1, Host.Storage.valueAt, hs3BSlot,
        Bind.bind, Except.bind, Pure.pure, Except.pure, Option.mapM, Except.mapError]
    have hAuth0 : SacContractBalance.authorized sacCtx.storage s3Store wVaultId
        (fun _ => (SacMetadata.asset sacCtx.storage sSpentDep.store).bind fun a =>
          SacClassic.authRequired (StellarAsset.classicContext sacCtx) a sSpentDep.classic) =
        .ok true := by
      rw [SacContractBalance.authorized_missing _ _ _ _ hRead0, hAR]; rfl
    let u := Host.Storage.updateSlot s3Store bSlot
      (some ⟨SacContractBalance.encode ⟨100, true, false⟩, some 100⟩)
    have hPut : Host.Storage.putContractData sacCtx.storage s3Store .persistent
        (SacContractBalance.key wVaultId) (SacContractBalance.encode ⟨100, true, false⟩) = .ok u := by
      rw [Host.Storage.put_contract_data_spec]; simp [bSlot, (hEnfS _).2, hs3BSlot, hSacTtlPers]; rfl
    have hAtU : u bSlot = some ⟨SacContractBalance.encode ⟨100, true, false⟩, some 100⟩ := by
      dsimp only [u]; rw [Host.Storage.update_slot_same]
    have hPrepU : Host.Storage.prepareTtl sacCtx.storage u sacCtx.time bSlot
        SacContractBalance.balanceExtension =
        .ok ⟨SacContractBalance.encode ⟨100, true, false⟩, 100⟩ := by
      have hNotOld : ¬((100 : UInt32).toNat < sacCtx.time.sequence.toNat) := by decide
      simp only [Host.Storage.prepareTtl, (hEnfS bSlot).1, hAtU, hNotOld, ↓reduceIte]
      rfl
    have hExtU : SacContractBalance.extend sacCtx.storage sacCtx.time u wVaultId =
        .ok sDepSacStore := by
      unfold SacContractBalance.extend; rw [Host.Storage.extend_contract_data_ttl_spec]
      have hRem : (⟨SacContractBalance.encode ⟨100, true, false⟩, 100⟩ :
          Host.Storage.TtlEntry RuntimeVal).remaining sacCtx.time ≤
          SacContractBalance.balanceThreshold.toNat := by decide
      have hApp : Host.Storage.applyTtl u bSlot
          ⟨SacContractBalance.encode ⟨100, true, false⟩, 100⟩
          (UInt32.ofNat (min (sacCtx.time.sequence.toNat +
            SacContractBalance.balanceExtension.toNat) sacCtx.time.maxLiveUntil.toNat)) =
          sDepSacStore := by
        funext sl
        by_cases hEq : sl = bSlot
        · subst sl; rw [Host.Storage.apply_ttl_at_slot _ _ _ _ hAtU]
          dsimp only [sDepSacStore]; rw [Host.Storage.update_slot_same]
          have hDead : (if (100 : UInt32).toNat <
              (UInt32.ofNat (min (sacCtx.time.sequence.toNat +
                SacContractBalance.balanceExtension.toNat) sacCtx.time.maxLiveUntil.toNat)).toNat then
              UInt32.ofNat (min (sacCtx.time.sequence.toNat +
                SacContractBalance.balanceExtension.toNat) sacCtx.time.maxLiveUntil.toNat)
              else (100 : UInt32)) = 518500 := by decide
          rw [hDead]
        · rw [Host.Storage.apply_ttl_other_slot _ _ _ _ _ hEq]
          dsimp only [u, sDepSacStore]
          rw [Host.Storage.update_slot_other _ _ _ _ hEq,
            Host.Storage.update_slot_other _ _ _ _ hEq]
      simp [bSlot, hSacOrd, hPrepU, hRem, hApp, Except.map, Except.mapError]
    let clawInit : Except HostError SacContractBalance.BalanceValue :=
      Except.map (fun flag => ⟨0, true, flag⟩)
        ((SacMetadata.asset sacCtx.storage sSpentDep.store).bind (fun a =>
          SacClassic.clawbackEnabled (StellarAsset.classicContext sacCtx) a sSpentDep.classic))
    have hClawInit : clawInit = .ok ⟨0, true, false⟩ := by
      dsimp only [clawInit]; rw [hCE]; rfl
    unfold SacContractBalance.receive
    change ((do
      unless ← SacContractBalance.authorized sacCtx.storage s3Store wVaultId _ do
        throw (HostError.hostError 0 11)) >>= fun _ => do
      let value ← match ← SacContractBalance.read sacCtx.storage s3Store wVaultId with
        | some value => pure value
        | none => clawInit
      let updated := value.amount + 100
      if SacContractBalance.Fits updated then
        (Host.Storage.putContractData sacCtx.storage s3Store .persistent
          (SacContractBalance.key wVaultId)
          (SacContractBalance.encode { value with amount := updated })).mapError
            HostError.ofStorageError >>=
          fun u' => SacContractBalance.extend sacCtx.storage sacCtx.time u' wVaultId
      else throw (HostError.hostError 0 12)) = .ok sDepSacStore
    rw [hAuth0]
    simp [hRead0, hClawInit, hFitsSac100, hPut, hExtU,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
  have hReceiveDep : StellarAsset.receive sacCtx sSpentDep wVaultAddr 100 =
      .ok { sSpentDep with store := sDepSacStore } := by
    unfold StellarAsset.receive
    dsimp only [wVaultAddr]
    change (SacContractBalance.receive sacCtx.storage sacCtx.time sSpentDep.store wVaultId 100
      (fun _ => (SacMetadata.asset sacCtx.storage sSpentDep.store).bind fun a =>
        SacClassic.authRequired (StellarAsset.classicContext sacCtx) a sSpentDep.classic)
      (fun _ => (SacMetadata.asset sacCtx.storage sSpentDep.store).bind fun a =>
        SacClassic.clawbackEnabled (StellarAsset.classicContext sacCtx) a sSpentDep.classic)).map
      (fun store => { sSpentDep with store }) = .ok { sSpentDep with store := sDepSacStore }
    dsimp only [sSpentDep, sLiveDep] at hReceiveDepStore ⊢
    rw [hChkStore] at hReceiveDepStore ⊢
    rw [hReceiveDepStore]; rfl
  let sRecDep : LedgerState.State := { sSpentDep with store := sDepSacStore }
  obtain ⟨hSacAssetDep, hSacMetaDep⟩ := hSacMetaOf sDepSacStore (by
    intro k
    dsimp only [sDepSacStore, bSlot]
    rw [Host.Storage.update_slot_other _ _ _ _ (hPersNeInstS _ _).symm, hs3Sac])
  let evDep : Events.Buffer :=
    Events.record sRecDep.events sacCtx.contractId
      [SacMetadata.symbolValue "transfer", wAlice.value, wVaultAddr.value,
        RuntimeVal.string (SacMetadata.text .native).name]
      (StellarAsset.amountData 100 none)
  have hEvDepOk :
      StellarAsset.transferEvent sacCtx sRecDep wAlice wVaultAddr none 100 = .ok evDep := by
    have hNeAV : wAlice ≠ wVaultAddr := by intro h; cases h
    unfold StellarAsset.transferEvent
    change (do
      let data := StellarAsset.amountData 100 none
      let tr := ([SacMetadata.symbolValue "transfer", wAlice.value, wVaultAddr.value], data)
      let (topics, payload) ←
        if wAlice = wVaultAddr then pure tr
        else if ← (SacMetadata.asset sacCtx.storage sRecDep.store).bind
            (fun a => pure (SacClassic.isIssuer a wAliceId)) then
          pure ([SacMetadata.symbolValue "mint", wVaultAddr.value], data)
        else if ← (SacMetadata.asset sacCtx.storage sRecDep.store).bind (fun _ => pure false) then
          pure ([SacMetadata.symbolValue "burn", wAlice.value], StellarAsset.intValue 100)
        else pure tr
      let metadata ← SacMetadata.metadata sacCtx.storage sRecDep.store
      return Events.record sRecDep.events sacCtx.contractId
        (topics ++ [RuntimeVal.string metadata.name]) payload) = .ok evDep
    have hRA : SacMetadata.asset sacCtx.storage sRecDep.store = .ok .native := hSacAssetDep
    have hRM : SacMetadata.metadata sacCtx.storage sRecDep.store =
        .ok (SacMetadata.text .native) := hSacMetaDep
    simp [evDep, hNeAV, hRA, hRM, SacClassic.isIssuer, SacClassic.issuer,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hSacTrDep : StellarAsset.transfer sacCtx pushedSacDep wAlice wVaultAddr none 100 =
      .ok { sRecDep with events := evDep } :=
    StellarAsset.transfer_effect sacCtx pushedSacDep sCheckedDep sLiveDep sSpentDep sRecDep
      wAlice wVaultAddr none 100 evDep (by decide) hCheckedDepOk hExtDepOk hSpendDep
      hReceiveDep hEvDepOk
  let sAfterTrIn := LedgerState.popAuthFrame { sRecDep with events := evDep }
  have hTrInOk : sacTransferIn wVaultCtx sPrevDep wSacId wAlice wAlice 100 = .ok sAfterTrIn := by
    have hRe : LedgerState.checkReentry .prohibited sPrevDep.activeFrames wSacId = .ok () := rfl
    have hCidEq : wVaultCtx.contractId = wVaultId := rfl
    unfold sacTransferIn callSac
    simp only [↓reduceIte, hSacNeVault, hRe, Bind.bind, Except.bind, Pure.pure, Except.pure,
      Except.map]
    rw [hCidEq]
    dsimp only [sacCtx, wVaultAddr, pushedSacDep, wSacDepInv] at hSacTrDep
    rw [hSacTrDep]
  -- `increaseTotalSupply` (`0 -> 100000`) and `updateBalances` (`wAlice: 0 -> 100000`)
  have hSupNone_trIn : sAfterTrIn.store supSlot = none := by
    have hEq : sAfterTrIn.store = sDepSacStore := rfl
    rw [hEq]; dsimp only [sDepSacStore, supSlot, bSlot]
    rw [Host.Storage.update_slot_other _ _ _ _ (hVNeS _ _ _ _), hs3PersV]
  have hIncSupOk : FungibleToken.increaseTotalSupply wVaultCtx sAfterTrIn 100000 =
      .ok { sAfterTrIn with store := sDepSupStore } := by
    have hSup0 := hSupZeroOf sAfterTrIn hSupNone_trIn
    have hEq : sAfterTrIn.store = sDepSacStore := rfl
    simp [FungibleToken.increaseTotalSupply, hSup0, f100000, SDK.Storage.set_spec,
      Host.Storage.put_contract_data_spec, (hEnfV _).2, FungibleToken.totalSupplyCodec,
      hEq, show sDepSacStore (wVaultCtx.storage.slot .persistent FungibleToken.totalSupplyKey) =
        none from hSupNone_trIn, hTtlPers, sDepSupStore, supSlot,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
  let sAfterInc := { sAfterTrIn with store := sDepSupStore }
  have hBalNone_inc : sAfterInc.store balASlot = none := by
    dsimp only [sAfterInc, sDepSupStore, sDepSacStore, balASlot, supSlot, bSlot]
    rw [Host.Storage.update_slot_other _ _ _ _ hSupNeBalA,
      Host.Storage.update_slot_other _ _ _ _ (hVNeS _ _ _ _), hs3PersV]
  have hUpdBalDepOk : FungibleToken.updateBalances wVaultCtx sAfterInc none (some wAlice) 100000 =
      .ok { sAfterInc with store := s4Store } := by
    have hBal0 := hBalZeroOf sAfterInc hBalNone_inc
    simp [FungibleToken.updateBalances, FungibleToken.creditBalance, hBal0, f100000,
      SDK.Storage.set_spec, Host.Storage.put_contract_data_spec, (hEnfV _).2,
      FungibleToken.balanceCodec,
      show sDepSupStore (wVaultCtx.storage.slot .persistent (FungibleToken.balanceKey wAlice)) =
        none from hBalNone_inc,
      hTtlPers, sAfterInc, s4Store, balASlot,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
  have hDepIntOk : depositInternal wVaultCtx sPrevDep wAlice 100 100000 wAlice wAlice =
      .ok { sAfterInc with store := s4Store } := by
    have hOff := hGetOffOf sPrevDep hs3Off
    have hSup := hSupZeroOf sPrevDep (hs3PersV FungibleToken.totalSupplyKey)
    have hQSac := hQuerySacOf sPrevDep hs3Asset
    have hF2 : FitsI128 (100000 + virtualShares 3) := by decide
    unfold depositInternal
    simp [hOff, hSup, f100000, hF2, hQSac, hTrInOk, hIncSupOk, sAfterInc, hUpdBalDepOk,
      MAX_DECIMALS_OFFSET, Bind.bind, Except.bind]
  let s4 := emitDeposit wVaultCtx { sAfterInc with store := s4Store } wAlice wAlice wAlice 100 100000
  have hDepOk : deposit wVaultCtx s3p1 100 wAlice wAlice wAlice = .ok (100000, s4) := by
    have hNotEx : ¬(maxMintUnderSupplyBound 0 3 < 100000) := by decide
    unfold deposit
    rw [hAuthDepRoot]
    simp only [Bind.bind, Except.bind]
    rw [hPrev2]
    simp [hMaxBound_p2, hNotEx, hDepIntOk, s4, Pure.pure, Except.pure]
  have hs4Ok : cappedDeposit wVaultCtx s3 100 wAlice wAlice wAlice = .ok (100000, s4) := by
    unfold cappedDeposit
    simp only [hPrev1, hSup_p1, hCapOk_p1, hDepOk, Bind.bind, Except.bind]
  -- Key properties of `s4` entering Step 5 (`withdraw` of `40` XLM)
  have hs4StoreEq : s4.store = s4Store := rfl
  have hs4ClEq : s4.classic = wInitClassic.putAccount wAliceId { balance := 900 } := rfl
  have hs4NoSa : s4.signedAuthorization = none := by
    simp [s4, emitDeposit, sAfterInc, sAfterTrIn, LedgerState.popAuthFrame, sRecDep,
      sSpentDep, sLiveDep, hChkNoSa]
  have hs4Ttl : s4.contractTtl (ContractTtl.slot (.instance wSacId)) =
      some ⟨.instance .stellarAsset, some 500000⟩ := hExtDepTtl
  -- Step 5: `withdraw wVaultCtx s4Wdr 40 wAlice wAlice wAlice = .ok (40000, s5)`
  let s4Wdr : LedgerState.State :=
    { s4 with auth := SourceAccountAuth.State.start wAliceId wWdrRoot [wWdrGrant] }
  let authWdr1 : SourceAccountAuth.State :=
    { source := wAliceId
      frames := [wWdrRoot]
      trackers := [{ root := wWdrGrant, frames := [{ invocation := wWdrRoot, matched := some [] }],
                     consumed := [[]] }]
      invokerTrackers := [] }
  have hAuthWdrRoot : LedgerState.authorizeAddress wVaultCtx s4Wdr wAlice.toStrKey =
      .ok { s4Wdr with auth := authWdr1 } := by
    have hSel : Auth.select wWdrGrant [] none true wWdrRoot = some [] :=
      (Auth.select_root_iff wWdrGrant [] true wWdrRoot).mpr ⟨rfl, by decide, rfl⟩
    have hSrc : SourceAccountAuth.authorize s4Wdr.auth wAliceId .current = .ok authWdr1 := by
      dsimp only [s4Wdr]
      simp [SourceAccountAuth.authorize, SourceAccountAuth.State.start,
        SourceAccountAuth.State.ofGrants, SourceAccountAuth.State.pushFrame,
        SourceAccountAuth.consumeFirst, SourceAccountAuth.allowNewRoot,
        SourceAccountAuth.blocksNewRoot, Auth.consumeFirst, Auth.Tracker.push,
        Auth.Tracker.extendMatch, Auth.nearestMatched, Auth.Invocation.withArgs, hSel]
      rfl
    have hNoSa : s4Wdr.signedAuthorization = none := hs4NoSa
    simp [LedgerState.authorizeAddress, hNoSa, wAlice, StellarAsset.Address.toStrKey,
      hSrc, Except.map, Except.mapError]
  let sAuthWdr : LedgerState.State := { s4Wdr with auth := authWdr1 }
  have hReWdr : LedgerState.checkReentry .prohibited sAuthWdr.activeFrames wSacId = .ok () := by
    simp [LedgerState.State.activeFrames, sAuthWdr, s4Wdr, hs4NoSa, authWdr1]
    rfl
  obtain ⟨hTA_wdr1, hTtl_w1⟩ := hTotalAssetsOf sAuthWdr 100 hs4NoSa hReWdr rfl hs4Asset hs4Ttl
    hSacBal100
  let sMaxWdr : LedgerState.State :=
    { sAuthWdr with
      contractTtl := LedgerState.effectiveReferences sAuthWdr.store sAuthWdr.contractTtl }
  have hMaxWithdraw : maxWithdrawState wVaultCtx sAuthWdr wAlice = .ok (100, sMaxWdr) := by
    have hBalA := hBal100kOf sAuthWdr hs4BalA
    have hOff := hGetOffOf sMaxWdr hs4Off
    have hSup := hSup100kOf sMaxWdr hs4Sup
    have hF_EA : FitsI128 (effectiveAssets 100) := by decide
    have hF_ES : FitsI128 (effectiveSupply 100000 3) := by decide
    have hCalc : previewRedeem 100 100000 3 100000 = 100 := by decide
    dsimp only [sMaxWdr] at hOff hSup
    unfold maxWithdrawState previewRedeemState checkedConvertToAssets
    rw [hBalA]
    simp only [Bind.bind, Except.bind]
    rw [hTA_wdr1]
    simp [f100, hF_EA, hOff, hSup, hF_ES, hCalc, sMaxWdr, MAX_DECIMALS_OFFSET,
      Pure.pure, Except.pure]
  have hReWdr2 : LedgerState.checkReentry .prohibited sMaxWdr.activeFrames wSacId = .ok () := by
    simp [LedgerState.State.activeFrames, sMaxWdr, sAuthWdr, s4Wdr, hs4NoSa, authWdr1]
    rfl
  obtain ⟨hTA_wdr2, hTtl_w2⟩ := hTotalAssetsOf sMaxWdr 100 hs4NoSa hReWdr2 rfl hs4Asset hTtl_w1
    hSacBal100
  let sPrevWdr : LedgerState.State :=
    { sMaxWdr with
      contractTtl := LedgerState.effectiveReferences sMaxWdr.store sMaxWdr.contractTtl }
  have hPrevWithdraw : previewWithdrawState wVaultCtx sMaxWdr 40 = .ok (40000, sPrevWdr) := by
    have hOff := hGetOffOf sMaxWdr hs4Off
    have hSup := hSup100kOf sMaxWdr hs4Sup
    have hF_ES : FitsI128 (effectiveSupply 100000 3) := by decide
    have hF_EA : FitsI128 (effectiveAssets 100) := by decide
    have hCalc : previewWithdraw 100 100000 3 40 = 40000 := by decide
    unfold previewWithdrawState checkedConvertToShares
    rw [hOff]
    simp only [Bind.bind, Except.bind, show ¬(MAX_DECIMALS_OFFSET < (3 : UInt32)) by decide,
      ↓reduceIte, show ¬((40 : Int) < 0) by decide, show ¬((40 : Int) = 0) by decide]
    rw [hSup]
    simp [hF_ES, hTA_wdr2, hF_EA, hCalc, f40000, sPrevWdr, Pure.pure, Except.pure]
  -- `withdrawInternal`: debit `40,000` shares (`100,000 -> 60,000`), decrement supply, SAC transfer out `40` XLM
  let sWdrBalStore := Host.Storage.updateSlot s4Store balASlot
    (some ⟨encodeI128 60000, some 100⟩)
  let sWdrSupStore := Host.Storage.updateSlot sWdrBalStore supSlot
    (some ⟨encodeI128 60000, some 100⟩)
  let s5Store := Host.Storage.updateSlot sWdrSupStore bSlot
    (some ⟨SacContractBalance.encode ⟨60, true, false⟩, some 518500⟩)
  have hUpdBalWdr : FungibleToken.updateBalances wVaultCtx sPrevWdr (some wAlice) none 40000 =
      .ok { sPrevWdr with store := sWdrBalStore } := by
    have hBalA := hBal100kOf sPrevWdr hs4BalA
    have hNotLt : ¬((100000 : Int) < 40000) := by decide
    have hSub : (100000 : Int) - 40000 = 60000 := by decide
    have hPrStore : sPrevWdr.store = s4Store := rfl
    simp [FungibleToken.updateBalances, FungibleToken.debitBalance, hBalA, hNotLt, hSub, f60000,
      SDK.Storage.set_spec, Host.Storage.put_contract_data_spec, (hEnfV _).2,
      FungibleToken.balanceCodec, hPrStore,
      show s4Store (wVaultCtx.storage.slot .persistent (FungibleToken.balanceKey wAlice)) =
        some ⟨encodeI128 100000, some 100⟩ from hs4BalA,
      sWdrBalStore, balASlot,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
  let sAfterDebit := { sPrevWdr with store := sWdrBalStore }
  have hsWdrBal_sup : sWdrBalStore supSlot = some ⟨encodeI128 100000, some 100⟩ := by
    dsimp only [sWdrBalStore, balASlot, supSlot]
    rw [Host.Storage.update_slot_other _ _ _ _ hSupNeBalA.symm, hs4Sup]
  have hDecSupWdr : FungibleToken.decreaseTotalSupply wVaultCtx sAfterDebit 40000 =
      .ok { sAfterDebit with store := sWdrSupStore } := by
    have hSup100k := hSup100kOf sAfterDebit hsWdrBal_sup
    have hNotLt : ¬((100000 : Int) < 40000) := by decide
    have hSub : (100000 : Int) - 40000 = 60000 := by decide
    simp [FungibleToken.decreaseTotalSupply, hSup100k, hNotLt, hSub, f60000,
      SDK.Storage.set_spec, Host.Storage.put_contract_data_spec, (hEnfV _).2,
      FungibleToken.totalSupplyCodec, sAfterDebit,
      show sWdrBalStore (wVaultCtx.storage.slot .persistent FungibleToken.totalSupplyKey) =
        some ⟨encodeI128 100000, some 100⟩ from hsWdrBal_sup,
      sWdrSupStore, supSlot,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
  let sAfterDec := { sAfterDebit with store := sWdrSupStore }
  have hsWdrSup_asset : sWdrSupStore (wVaultCtx.storage.slot .instance assetAddressKey) =
      some ⟨wSacAddr.value, none⟩ := by
    dsimp only [sWdrSupStore, sWdrBalStore, supSlot, balASlot]
    rw [Host.Storage.update_slot_other _ _ _ _ (hPersNeInstV _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInstV _ _).symm, hs4Asset]
  have hsWdrSup_bSlot : sWdrSupStore bSlot =
      some ⟨SacContractBalance.encode ⟨100, true, false⟩, some 518500⟩ := by
    dsimp only [sWdrSupStore, sWdrBalStore, supSlot, balASlot, bSlot]
    rw [Host.Storage.update_slot_other _ _ _ _ (hVNeS _ _ _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hVNeS _ _ _ _).symm, hs4BSlot]
  have hsWdrSup_sacInst : ∀ k, sWdrSupStore (sacCtx.storage.slot .instance k) =
      wInitStore (sacCtx.storage.slot .instance k) := by
    intro k
    dsimp only [sWdrSupStore, sWdrBalStore, s4Store, sDepSupStore, sDepSacStore,
      supSlot, balASlot, bSlot]
    rw [Host.Storage.update_slot_other _ _ _ _ (hVNeS _ _ _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hVNeS _ _ _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hVNeS _ _ _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hVNeS _ _ _ _).symm,
      Host.Storage.update_slot_other _ _ _ _ (hPersNeInstS _ _).symm, hs3Sac]
  -- Underlying SAC transfer (`40` XLM from `wVaultAddr` to `wAlice`) via direct contract-invoker auth!
  let wSacWdrInv : Auth.Invocation RuntimeVal :=
    ⟨wSacId, "transfer", [wVaultAddr.value, wAlice.value, StellarAsset.intValue 40]⟩
  let pushedSacWdr := LedgerState.pushAuthFrame wSacWdrInv sAfterDec
  have hSacWdrAuth : StellarAsset.authorize pushedSacWdr wVaultAddr (some sacCtx) =
      .ok pushedSacWdr := by
    have hNoSa : pushedSacWdr.signedAuthorization = none := by
      simp [pushedSacWdr, LedgerState.pushAuthFrame, sAfterDec, sAfterDebit, sPrevWdr, sMaxWdr,
        sAuthWdr, s4Wdr, hs4NoSa]
    have hPAuth : pushedSacWdr.auth = authWdr1.pushFrame wSacWdrInv := rfl
    have hInvOk : SourceAccountAuth.authorizeContract (authWdr1.pushFrame wSacWdrInv)
        wVaultId .current = .ok (authWdr1.pushFrame wSacWdrInv) := rfl
    have hEqSt :
        { pushedSacWdr with
          auth := authWdr1.pushFrame wSacWdrInv
          signedAuthorization := none } = pushedSacWdr := by
      cases h : pushedSacWdr
      rw [h] at hNoSa hPAuth
      cases hNoSa; cases hPAuth; rfl
    simp [StellarAsset.authorize, LedgerState.authorizeAddressOpt,
      hNoSa, wVaultAddr, StellarAsset.Address.toStrKey, hPAuth, hInvOk,
      Except.map, Except.mapError]
    exact hEqSt
  obtain ⟨hExtWdrOk, _⟩ := hSacExtend pushedSacWdr hTtl_w2
  let sLiveWdr : LedgerState.State :=
    { pushedSacWdr with
      contractTtl := LedgerState.effectiveReferences pushedSacWdr.store pushedSacWdr.contractTtl }
  obtain ⟨hSacAssetWdr, hSacMetaWdr⟩ := hSacMetaOf sWdrSupStore hsWdrSup_sacInst
  have hSpendWdrStore : SacContractBalance.spend sacCtx.storage sacCtx.time sWdrSupStore wVaultId 40
      (fun _ => (SacMetadata.asset sacCtx.storage sLiveWdr.store).bind fun a =>
        SacClassic.authRequired (StellarAsset.classicContext sacCtx) a sLiveWdr.classic) =
      .ok s5Store := by
    have hRR100 : SacContractBalance.readRaw sacCtx.storage sWdrSupStore wVaultId =
        .ok (some (SacContractBalance.encode ⟨100, true, false⟩)) := by
      simp [SacContractBalance.readRaw, SacContractBalance.readLedgerSlot, bSlot, (hEnfS _).1,
        Host.Storage.valueAt, hsWdrSup_bSlot,
        Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
    have hRead100 : SacContractBalance.read sacCtx.storage sWdrSupStore wVaultId =
        .ok (some ⟨100, true, false⟩) := by
      simp [SacContractBalance.read, hRR100,
        SacContractBalance.decode_encode ⟨100, true, false⟩ hFitsSac100,
        Bind.bind, Except.bind, Option.mapM, Functor.map, Except.map]
    have hAuth100 : SacContractBalance.authorized sacCtx.storage sWdrSupStore wVaultId
        (fun _ => (SacMetadata.asset sacCtx.storage sLiveWdr.store).bind fun a =>
          SacClassic.authRequired (StellarAsset.classicContext sacCtx) a sLiveWdr.classic) =
        .ok true :=
      SacContractBalance.authorized_present sacCtx.storage sWdrSupStore wVaultId _ _ hRead100
    have hPut60 : Host.Storage.putContractData sacCtx.storage sWdrSupStore .persistent
        (SacContractBalance.key wVaultId) (SacContractBalance.encode ⟨60, true, false⟩) =
        .ok s5Store := by
      rw [Host.Storage.put_contract_data_spec]
      simp [bSlot, (hEnfS _).2, hsWdrSup_bSlot, s5Store]
    have hAt60 : s5Store bSlot =
        some ⟨SacContractBalance.encode ⟨60, true, false⟩, some 518500⟩ := by
      dsimp only [s5Store]; rw [Host.Storage.update_slot_same]
    have hPrep60 : Host.Storage.prepareTtl sacCtx.storage s5Store sacCtx.time bSlot
        SacContractBalance.balanceExtension =
        .ok ⟨SacContractBalance.encode ⟨60, true, false⟩, 518500⟩ := by
      have hNotOld : ¬((518500 : UInt32).toNat < sacCtx.time.sequence.toNat) := by decide
      simp only [Host.Storage.prepareTtl, (hEnfS bSlot).1, hAt60, hNotOld, ↓reduceIte]
      rfl
    have hExt60 : SacContractBalance.extend sacCtx.storage sacCtx.time s5Store wVaultId =
        .ok s5Store := by
      unfold SacContractBalance.extend; rw [Host.Storage.extend_contract_data_ttl_spec]
      have hRem : ¬((⟨SacContractBalance.encode ⟨60, true, false⟩, 518500⟩ :
          Host.Storage.TtlEntry RuntimeVal).remaining sacCtx.time ≤
          SacContractBalance.balanceThreshold.toNat) := by decide
      simp [bSlot, hSacOrd, hPrep60, hRem, Except.map, Except.mapError]
    have hNotLt : ¬((100 : Int) < 40) := by decide
    change ((do
      unless ← SacContractBalance.authorized sacCtx.storage sWdrSupStore wVaultId _ do
        throw (HostError.hostError 0 11)) >>= fun _ => do
      match ← SacContractBalance.read sacCtx.storage sWdrSupStore wVaultId with
      | none => if (40 : Int) > 0 then throw (HostError.hostError 0 10) else return sWdrSupStore
      | some value =>
        if value.amount < 40 then throw (HostError.hostError 0 10)
        let updated := value.amount - 40
        if SacContractBalance.Fits updated then
          (Host.Storage.putContractData sacCtx.storage sWdrSupStore .persistent
            (SacContractBalance.key wVaultId)
            (SacContractBalance.encode { value with amount := updated })).mapError
              HostError.ofStorageError >>=
            fun u' => SacContractBalance.extend sacCtx.storage sacCtx.time u' wVaultId
        else throw (HostError.hostError 0 12)) = .ok s5Store
    rw [hAuth100]
    simp [hRead100, hNotLt, hFitsSac60, hPut60, hExt60,
      Bind.bind, Except.bind, Pure.pure, Except.pure, Except.mapError]
  have hSpendWdr : StellarAsset.spend sacCtx sLiveWdr wVaultAddr 40 =
      .ok { sLiveWdr with store := s5Store } := by
    unfold StellarAsset.spend
    dsimp only [wVaultAddr]
    change (SacContractBalance.spend sacCtx.storage sacCtx.time sLiveWdr.store wVaultId 40
      (fun _ => (SacMetadata.asset sacCtx.storage sLiveWdr.store).bind fun a =>
        SacClassic.authRequired (StellarAsset.classicContext sacCtx) a sLiveWdr.classic)).map
      (fun store => { sLiveWdr with store }) = .ok { sLiveWdr with store := s5Store }
    dsimp only [sLiveWdr] at hSpendWdrStore ⊢
    have hPSStore : pushedSacWdr.store = sWdrSupStore := rfl
    rw [hPSStore] at hSpendWdrStore ⊢
    rw [hSpendWdrStore]; rfl
  let sSpentWdr : LedgerState.State := { sLiveWdr with store := s5Store }
  obtain ⟨hSacAsset5, hSacMeta5⟩ := hSacMetaOf s5Store (by
    intro k
    dsimp only [s5Store, bSlot]
    rw [Host.Storage.update_slot_other _ _ _ _ (hPersNeInstS _ _).symm]
    exact hsWdrSup_sacInst k)
  have hReceiveWdr : StellarAsset.receive sacCtx sSpentWdr wAlice 40 =
      .ok { sSpentWdr with classic := sSpentWdr.classic.putAccount wAliceId { balance := 940 } } := by
    have hSpAcc : sSpentWdr.classic.accounts wAliceId = some { balance := 900 } := by
      have hClEq : sSpentWdr.classic = wInitClassic.putAccount wAliceId { balance := 900 } := hs4ClEq
      rw [hClEq]; simp [SacClassic.State.putAccount]
    have hChg : SacClassic.applyDelta (StellarAsset.classicContext sacCtx) .native
        sSpentWdr.classic wAliceId 40 =
        .ok (sSpentWdr.classic.putAccount wAliceId { balance := 940 }) :=
      SacClassic.native_account_changed (StellarAsset.classicContext sacCtx) sSpentWdr.classic
        wAliceId { balance := 900 } 40 (0, SacClassic.maxI64) (by decide) rfl hSpAcc rfl (by decide)
    unfold StellarAsset.receive
    change (SacMetadata.asset sacCtx.storage sSpentWdr.store).bind (fun asset => do
      unless ← SacClassic.authorized (StellarAsset.classicContext sacCtx) asset
          sSpentWdr.classic wAliceId do
        throw (HostError.hostError 0 11)
      if (40 : Int) > SacClassic.maxI64 then throw SacClassic.amountOverflow
      let classic ← SacClassic.applyDelta (StellarAsset.classicContext sacCtx) asset
        sSpentWdr.classic wAliceId 40
      return { sSpentWdr with classic }) = .ok _
    have hNoOv : ¬((40 : Int) > SacClassic.maxI64) := by decide
    have hSpA : SacMetadata.asset sacCtx.storage sSpentWdr.store = .ok .native := hSacAsset5
    simp [hSpA, SacClassic.authorized, SacClassic.issuer, hNoOv, hChg,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  let sRecWdr : LedgerState.State :=
    { sSpentWdr with classic := sSpentWdr.classic.putAccount wAliceId { balance := 940 } }
  let evWdr : Events.Buffer :=
    Events.record sRecWdr.events sacCtx.contractId
      [SacMetadata.symbolValue "transfer", wVaultAddr.value, wAlice.value,
        RuntimeVal.string (SacMetadata.text .native).name]
      (StellarAsset.amountData 40 none)
  have hEvWdrOk :
      StellarAsset.transferEvent sacCtx sRecWdr wVaultAddr wAlice none 40 = .ok evWdr := by
    have hNeVA : wVaultAddr ≠ wAlice := by intro h; cases h
    unfold StellarAsset.transferEvent
    change (do
      let data := StellarAsset.amountData 40 none
      let tr := ([SacMetadata.symbolValue "transfer", wVaultAddr.value, wAlice.value], data)
      let (topics, payload) ←
        if wVaultAddr = wAlice then pure tr
        else if ← (SacMetadata.asset sacCtx.storage sRecWdr.store).bind (fun _ => pure false) then
          pure ([SacMetadata.symbolValue "mint", wAlice.value], data)
        else if ← (SacMetadata.asset sacCtx.storage sRecWdr.store).bind
            (fun a => pure (SacClassic.isIssuer a wAliceId)) then
          pure ([SacMetadata.symbolValue "burn", wVaultAddr.value], StellarAsset.intValue 40)
        else pure tr
      let metadata ← SacMetadata.metadata sacCtx.storage sRecWdr.store
      return Events.record sRecWdr.events sacCtx.contractId
        (topics ++ [RuntimeVal.string metadata.name]) payload) = .ok evWdr
    have hRA : SacMetadata.asset sacCtx.storage sRecWdr.store = .ok .native := hSacAsset5
    have hRM : SacMetadata.metadata sacCtx.storage sRecWdr.store =
        .ok (SacMetadata.text .native) := hSacMeta5
    simp [evWdr, hNeVA, hRA, hRM, SacClassic.isIssuer, SacClassic.issuer,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  have hSacTrWdr : StellarAsset.transfer sacCtx pushedSacWdr wVaultAddr wAlice none 40 =
      .ok { sRecWdr with events := evWdr } :=
    StellarAsset.transfer_effect sacCtx pushedSacWdr pushedSacWdr sLiveWdr sSpentWdr sRecWdr
      wVaultAddr wAlice none 40 evWdr (by decide) hSacWdrAuth hExtWdrOk hSpendWdr
      hReceiveWdr hEvWdrOk
  let sAfterTrOut := LedgerState.popAuthFrame { sRecWdr with events := evWdr }
  have hTrOutOk : sacTransferOut wVaultCtx sAfterDec wSacId wAlice 40 = .ok sAfterTrOut := by
    have hRe : LedgerState.checkReentry .prohibited sAfterDec.activeFrames wSacId = .ok () := by
      simp [LedgerState.State.activeFrames, sAfterDec, sAfterDebit, sPrevWdr, sMaxWdr,
        sAuthWdr, s4Wdr, hs4NoSa, authWdr1]
      rfl
    have hCidEq : wVaultCtx.contractId = wVaultId := rfl
    unfold sacTransferOut callSac
    simp only [hSacNeVault, ↓reduceIte, hRe, Bind.bind, Except.bind, Pure.pure, Except.pure,
      Except.map]
    rw [hCidEq]
    dsimp only [sacCtx, wVaultAddr, pushedSacWdr, wSacWdrInv] at hSacTrWdr
    rw [hSacTrWdr]
  have hWdrIntOk : withdrawInternal wVaultCtx sPrevWdr wAlice wAlice 40 40000 wAlice =
      .ok sAfterTrOut := by
    have hQSac := hQuerySacOf sAfterDec hsWdrSup_asset
    unfold withdrawInternal
    simp [hUpdBalWdr, sAfterDebit, hDecSupWdr, sAfterDec, hQSac, hTrOutOk,
      Bind.bind, Except.bind, Pure.pure, Except.pure]
  let s5 := emitWithdraw wVaultCtx sAfterTrOut wAlice wAlice wAlice 40 40000
  have hs5Ok : withdraw wVaultCtx s4Wdr 40 wAlice wAlice wAlice = .ok (40000, s5) := by
    have hNotEx : ¬((100 : Int) < 40) := by decide
    have hAuthWdrRoot' : LedgerState.authorizeAddress wVaultCtx s4Wdr wAlice.toStrKey =
        .ok sAuthWdr := hAuthWdrRoot
    unfold withdraw
    rw [hAuthWdrRoot']
    simp only [Bind.bind, Except.bind, show ¬((40 : Int) < 0) by decide, ↓reduceIte,
      hMaxWithdraw, hNotEx, hPrevWithdraw, hWdrIntOk]
    rfl
  -- Final post-state balance and supply verification on `s5`
  have hs5StoreEq : s5.store = s5Store := rfl
  have hs5AliceSac : sacBalOf wSacId .native s5 wAlice = 940 := by
    have hCl5 : s5.classic.accounts wAliceId = some { balance := 940 } := by
      have hEq : s5.classic = sSpentWdr.classic.putAccount wAliceId { balance := 940 } := rfl
      rw [hEq]; simp [SacClassic.State.putAccount]
    simp [sacBalOf, wAlice, sacClassicBalOf, SacClassic.issuer, hCl5]
  have hs5VaultSac : sacBalOf wSacId .native s5 wVaultAddr = 60 := by
    have hs5BSlot : s5Store bSlot =
        some ⟨SacContractBalance.encode ⟨60, true, false⟩, some 518500⟩ := by
      dsimp only [s5Store]; rw [Host.Storage.update_slot_same]
    have hSlotEq : (⟨wSacId, .persistent, SacContractBalance.key wVaultId⟩ :
        Host.Storage.Slot Auth.ContractId RuntimeVal) = bSlot := rfl
    simp [sacBalOf, wVaultAddr, sacContractBalOf, hs5StoreEq, hSlotEq, Host.Storage.valueAt,
      hs5BSlot, SacContractBalance.decode_encode ⟨60, true, false⟩ hFitsSac60]
  have hs5AliceShares : FungibleToken.balOf wVaultCtx.contractId s5.store wAlice = 60000 := by
    have hs5BalA : s5Store balASlot = some ⟨encodeI128 60000, some 100⟩ := by
      dsimp only [s5Store, sWdrSupStore, sWdrBalStore, bSlot, supSlot, balASlot]
      rw [Host.Storage.update_slot_other _ _ _ _ (hVNeS _ _ _ _),
        Host.Storage.update_slot_other _ _ _ _ hSupNeBalA,
        Host.Storage.update_slot_same]
    have hSlotEq : (⟨wVaultCtx.contractId, .persistent, FungibleToken.balanceKey wAlice⟩ :
        Host.Storage.Slot Auth.ContractId RuntimeVal) = balASlot := rfl
    simp [FungibleToken.balOf, hs5StoreEq, hSlotEq, Host.Storage.valueAt, hs5BalA,
      FungibleToken.decodeSigned128_encodeI128 60000 f60000]
  have hs5Supply : FungibleToken.supplyOf wVaultCtx.contractId s5.store = 60000 := by
    have hs5Sup : s5Store supSlot = some ⟨encodeI128 60000, some 100⟩ := by
      dsimp only [s5Store, sWdrSupStore, bSlot, supSlot]
      rw [Host.Storage.update_slot_other _ _ _ _ (hVNeS _ _ _ _),
        Host.Storage.update_slot_same]
    have hSlotEq : (⟨wVaultCtx.contractId, .persistent, FungibleToken.totalSupplyKey⟩ :
        Host.Storage.Slot Auth.ContractId RuntimeVal) = supSlot := rfl
    simp [FungibleToken.supplyOf, hs5StoreEq, hSlotEq, Host.Storage.valueAt, hs5Sup,
      FungibleToken.decodeSigned128_encodeI128 60000 f60000]
  exact ⟨s1, s2, s3, s4, s5, hs1Ok, hs2Ok, hs3Ok, hs4Ok, hs5Ok,
    hs5AliceSac, hs5VaultSac, by omega, hs5AliceShares, hs5Supply⟩

#assert_module_standard_axioms

end SorobanLean.OpenZeppelin.FungibleVault
