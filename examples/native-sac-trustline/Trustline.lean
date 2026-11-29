import SorobanLean.Host.StellarAsset
import SorobanLean.ProofAudit

namespace NativeSacTrustline

open SorobanLean.Host
open SorobanLean.Wasm (Trap)
open SacClassic (AccountId Context State Trustline Liabilities fitsI64)

/-- The unchecked V1 subtraction is representable whenever Rust reaches it. -/
def SubtractionInRange (entry : Trustline) : Prop :=
  ∀ liabilities, entry.liabilities = some liabilities → liabilities.buying ≤ entry.limit →
    fitsI64 (entry.limit - liabilities.buying)

theorem valid_liabilities_subtraction (entry : Trustline) (limitFits : fitsI64 entry.limit)
    (valid : ∀ liabilities, entry.liabilities = some liabilities → 0 ≤ liabilities.buying) :
    SubtractionInRange entry := by
  intro liabilities present withinLimit
  have nonnegative := valid liabilities present
  unfold fitsI64 at *
  unfold SacClassic.minI64 SacClassic.maxI64 at *
  omega

/-- The audited Rust bounds calculation on a successfully decoded entry. -/
def nativeBounds (entry : Trustline) : Except Trap (Int × Int) := do
  if entry.balance < 0 then throw SacClassic.invalidClassicEntry
  match entry.liabilities with
  | none => return (0, entry.limit)
  | some liabilities =>
    if entry.limit < liabilities.buying then throw SacClassic.invalidClassicEntry
    return (liabilities.selling, entry.limit - liabilities.buying)

open Lean in
local macro "classicCheckedI64" : term =>
  pure (mkIdent (mkPrivateNameCore `SorobanLean.Host.SacClassic `SorobanLean.Host.SacClassic.checkedI64))

theorem bounds_matches (entry : Trustline) (safe : SubtractionInRange entry) :
    nativeBounds entry = SacClassic.trustlineBounds entry := by
  by_cases negative : entry.balance < 0
  · simp [nativeBounds, SacClassic.trustlineBounds, negative, Bind.bind, Except.bind, throw,
      throwThe, MonadExceptOf.throw]
  cases ext : entry.liabilities with
  | none =>
    simp [nativeBounds, SacClassic.trustlineBounds, negative, ext, Pure.pure, Except.pure]
  | some liabilities =>
    by_cases under : entry.limit < liabilities.buying
    · simp [nativeBounds, SacClassic.trustlineBounds, negative, ext, under, Bind.bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw]
    · let difference := entry.limit - liabilities.buying
      have fits : fitsI64 difference := safe liabilities ext (Int.le_of_not_gt under)
      have checked : classicCheckedI64 (entry.limit - liabilities.buying) = .ok difference := by
        change (if fitsI64 difference then Except.ok difference else Except.error SacClassic.arithOverflow) = _
        exact ite_eq_left fits
      simp [nativeBounds, SacClassic.trustlineBounds, negative, ext, under, checked, difference, Bind.bind,
        Except.bind, Pure.pure, Except.pure]

def nativeUpdate (entry : Trustline) (delta : Int) : Except Trap Trustline := do
  let (minimum, maximum) ← nativeBounds entry
  let next := entry.balance + delta
  if ¬ fitsI64 next then throw SacClassic.balanceError
  if next ≥ minimum ∧ next ≤ maximum then return {entry with balance := next}
  else throw SacClassic.balanceError

theorem update_matches (entry : Trustline) (delta : Int) (safe : SubtractionInRange entry) :
    nativeUpdate entry delta = do
      let bounds ← SacClassic.trustlineBounds entry
      let next ← SacClassic.changedBalance entry.balance delta bounds
      return {entry with balance := next} := by
  unfold nativeUpdate
  rw [bounds_matches entry safe]
  cases limits : SacClassic.trustlineBounds entry with
  | error why => rfl
  | ok bounds =>
    rcases bounds with ⟨minimum, maximum⟩
    by_cases fits : fitsI64 (entry.balance + delta) <;>
      by_cases range : minimum ≤ entry.balance + delta ∧ entry.balance + delta ≤ maximum <;>
      simp [SacClassic.changedBalance, fits, range, Bind.bind, Except.bind, Pure.pure, Except.pure,
        throw, throwThe, MonadExceptOf.throw]

/-- A classic trustline write has no TTL. Core sets the ledger modification
sequence at commit. The Host stages zero and clones the entry extension. -/
structure Write (Extension : Type) where
  key : SacClassic.Key
  trustline : Trustline
  lastModified : UInt32
  extension : Extension
  liveUntil : Option UInt32

def stageWrite (asset : ContractId.Asset) (account : AccountId) (extension : Extension)
    (entry : Trustline) (delta : Int) : Except Trap (Write Extension) :=
  (nativeUpdate entry delta).map fun next => ⟨.trustline asset account, next, 0, extension, none⟩

theorem staged_write_fields (asset : ContractId.Asset) (account : AccountId) (extension : Extension)
    (entry : Trustline) (delta : Int) (bounds : Int × Int)
    (checked : nativeBounds entry = .ok bounds)
    (fits : fitsI64 (entry.balance + delta))
    (range : bounds.1 ≤ entry.balance + delta ∧ entry.balance + delta ≤ bounds.2) :
    stageWrite asset account extension entry delta =
      .ok ⟨.trustline asset account, {entry with balance := entry.balance + delta}, 0, extension, none⟩ := by
  rcases bounds with ⟨minimum, maximum⟩
  simp [stageWrite, nativeUpdate, checked, fits, range, Except.map, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

/-- Classic credit-asset route. The native read, borrow, allocation, and put
effects are supplied in their typed enforcing-storage projection. -/
def transferCredit (ctx : Context) (asset : ContractId.Asset) (state : State)
    (issuer account : AccountId) (delta : Int) : Except Trap State := do
  if issuer = account then return state
  let entry ← SacClassic.readTrustline ctx asset state account
  let next ← nativeUpdate entry delta
  SacClassic.enforce ctx (.trustline asset account) .readWrite
  return state.putTrustline asset account next

theorem credit_route_matches (ctx : Context) (asset : ContractId.Asset) (state : State)
    (issuer account : AccountId) (delta : Int) (creditAsset : SacClassic.issuer asset = some issuer)
    (deltaFits : fitsI64 delta)
    (safe : ∀ entry, SacClassic.readTrustline ctx asset state account = .ok entry → SubtractionInRange entry) :
    transferCredit ctx asset state issuer account delta = SacClassic.applyDelta ctx asset state account delta := by
  by_cases own : issuer = account
  · simp [transferCredit, SacClassic.applyDelta, creditAsset, deltaFits, own, Pure.pure, Except.pure]
  cases fetched : SacClassic.readTrustline ctx asset state account with
  | error why =>
    simp [transferCredit, SacClassic.applyDelta, creditAsset, deltaFits, own, fetched, Bind.bind, Except.bind]
  | ok entry =>
    have updated := update_matches entry delta (safe entry fetched)
    simp [transferCredit, SacClassic.applyDelta, creditAsset, deltaFits, own, fetched, updated, Bind.bind,
      Except.bind, Pure.pure, Except.pure]
    cases SacClassic.trustlineBounds entry with
    | error why => rfl
    | ok bounds =>
      dsimp only
      cases SacClassic.changedBalance entry.balance delta bounds <;> rfl

def spendCredit (ctx : Context) (asset : ContractId.Asset) (state : State)
    (issuer account : AccountId) (amount : Int) : Except Trap State := do
  unless ← SacClassic.authorized ctx asset state account do throw (.hostError 0 11)
  unless fitsI64 amount do throw SacClassic.amountOverflow
  transferCredit ctx asset state issuer account (-amount)

/-- Relates the audited debit to the existing SAC guest model, including the
authorization decision taken before converting the nonnegative amount. -/
theorem spend_credit_matches (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (asset : ContractId.Asset) (issuer account : AccountId) (amount : Int)
    (assetRead : SacMetadata.asset ctx.storage state.store = .ok asset)
    (creditAsset : SacClassic.issuer asset = some issuer)
    (nonnegative : 0 ≤ amount) (fits : fitsI64 amount)
    (safe : ∀ entry, SacClassic.readTrustline (StellarAsset.classicContext ctx) asset state.classic account =
      .ok entry → SubtractionInRange entry) :
    (spendCredit (StellarAsset.classicContext ctx) asset state.classic issuer account amount).map
      (fun classic => {state with classic}) =
      StellarAsset.spend ctx state (.account account) amount := by
  have cap : ¬ SacClassic.maxI64 < amount := Int.not_lt.mpr fits.2
  have debitFits : fitsI64 (-amount) := by
    unfold fitsI64 SacClassic.minI64 SacClassic.maxI64 at *
    omega
  have transfer := credit_route_matches (StellarAsset.classicContext ctx) asset state.classic issuer account
    (-amount) creditAsset debitFits safe
  change _ = (SacMetadata.asset ctx.storage state.store).bind (fun selected => do
    unless ← SacClassic.authorized (StellarAsset.classicContext ctx) selected state.classic account do
      throw (.hostError 0 11)
    if amount > SacClassic.maxI64 then throw SacClassic.amountOverflow
    let classic ← SacClassic.applyDelta (StellarAsset.classicContext ctx) selected state.classic account (-amount)
    return {state with classic})
  simp [spendCredit, assetRead, fits, cap, transfer, Bind.bind, Except.bind,
    Pure.pure, Except.pure, Except.map]
  cases SacClassic.authorized (StellarAsset.classicContext ctx) asset state.classic account with
  | error error => rfl
  | ok allow =>
    cases allow
    · rfl
    · cases SacClassic.applyDelta (StellarAsset.classicContext ctx) asset state.classic account (-amount) <;> rfl

open GuestLedger (FrameStore StorageContext)
open SacContractBalance (BalanceValue)

def writeContractBalance (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner : Auth.ContractId) (value : BalanceValue) : Except Trap FrameStore := do
  let key := SacContractBalance.key owner
  let written ← (Storage.putContractData ctx store .persistent key
    ⟨SacContractBalance.encode value, none⟩).mapError GuestStorage.errorTrap
  (Storage.extendContractDataTtl ctx written time .persistent key
    (29 * 17280) (30 * 17280)).mapError GuestStorage.errorTrap

def checkedAddI128 (left right : BitVec 128) : Option Int :=
  if left.saddOverflow right then none else some (left + right).toInt

theorem checked_add_i128_matches (left right : Int)
    (leftFits : SacContractBalance.Fits left) (rightFits : SacContractBalance.Fits right) :
    checkedAddI128 (BitVec.ofInt 128 left) (BitVec.ofInt 128 right) =
      if SacContractBalance.Fits (left + right) then some (left + right) else none := by
  have leftValue := BitVec.toInt_ofInt_eq_self (w := 128) (n := left) (by decide) leftFits.1 leftFits.2
  have rightValue := BitVec.toInt_ofInt_eq_self (w := 128) (n := right) (by decide) rightFits.1 rightFits.2
  by_cases fits : SacContractBalance.Fits (left + right)
  · have value := BitVec.toInt_ofInt_eq_self (w := 128) (n := left + right) (by decide) fits.1 fits.2
    simp [checkedAddI128, BitVec.saddOverflow, leftValue, rightValue, fits,
      ← BitVec.ofInt_add, value]
    exact ⟨fits.2, fits.1⟩
  · simp [checkedAddI128, BitVec.saddOverflow, leftValue, rightValue, fits]
    unfold SacContractBalance.Fits at fits
    omega

/-- The contract address branch with an existing decoded BalanceValue. Both reads
see the same store because no writes intervene. -/
def receiveExisting (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner : Auth.ContractId) (value : BalanceValue) (amount : Int) : Except Trap FrameStore :=
  if !value.authorized then .error (.hostError 0 11)
  else match checkedAddI128 (BitVec.ofInt 128 value.amount) (BitVec.ofInt 128 amount) with
    | none => .error (.hostError 0 12)
    | some next => writeContractBalance ctx time store owner {value with amount := next}

open Lean in
local macro "requireAuthorized" : term =>
  pure (mkIdent (mkPrivateNameCore `SorobanLean.Host.SacContractBalance
    `SorobanLean.Host.SacContractBalance.requireAuthorized))

theorem receive_existing_matches (ctx : StorageContext) (time : Storage.LedgerTime)
    (store : FrameStore) (owner : Auth.ContractId) (value : BalanceValue) (amount : Int)
    (authRequired clawbackEnabled : SacContractBalance.IssuerFlag)
    (found : SacContractBalance.read ctx store owner = .ok (some value))
    (balanceFits : SacContractBalance.Fits value.amount) (amountFits : SacContractBalance.Fits amount) :
    receiveExisting ctx time store owner value amount =
      SacContractBalance.receive ctx time store owner amount authRequired clawbackEnabled := by
  have authorized := SacContractBalance.authorized_present ctx store owner authRequired value found
  have authCheck : requireAuthorized ctx store owner authRequired =
      if value.authorized then .ok () else .error (.hostError 0 11) := by
    change (do unless ← SacContractBalance.authorized ctx store owner authRequired do
      throw (Trap.hostError 0 11) : Except Trap Unit) = _
    rw [authorized]
    cases value.authorized <;> rfl
  have checked := checked_add_i128_matches value.amount amount balanceFits amountFits
  cases flag : value.authorized <;>
    by_cases fits : SacContractBalance.Fits (value.amount + amount) <;>
    simp [receiveExisting, checked, writeContractBalance, SacContractBalance.receive, authCheck, found, flag,
      fits, Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] <;>
    rfl

def creditExisting (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (owner : Auth.ContractId) (value : BalanceValue) (amount : Int) : Except Trap GuestLedger.State :=
  (receiveExisting ctx.storage ctx.time state.store owner value amount).map fun store =>
    {state with store}

theorem credit_existing_matches (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (owner : Auth.ContractId) (value : BalanceValue) (amount : Int)
    (found : SacContractBalance.read ctx.storage state.store owner = .ok (some value))
    (balanceFits : SacContractBalance.Fits value.amount) (amountFits : SacContractBalance.Fits amount) :
    creditExisting ctx state owner value amount =
      StellarAsset.receive ctx state (.contract owner) amount := by
  unfold creditExisting StellarAsset.receive
  rw [receive_existing_matches _ _ _ _ _ _ _ _ found balanceFits amountFits]

/-- Compose the two native projections at the post-debit state. -/
theorem debit_credit_matches (ctx : GuestLedger.Context) (state : GuestLedger.State)
    (asset : ContractId.Asset) (issuer account : AccountId) (owner : Auth.ContractId)
    (value : BalanceValue) (amount : Int)
    (assetRead : SacMetadata.asset ctx.storage state.store = .ok asset)
    (creditAsset : SacClassic.issuer asset = some issuer)
    (nonnegative : 0 ≤ amount) (fits : fitsI64 amount)
    (safe : ∀ entry, SacClassic.readTrustline (StellarAsset.classicContext ctx) asset state.classic account =
      .ok entry → SubtractionInRange entry)
    (found : SacContractBalance.read ctx.storage state.store owner = .ok (some value))
    (balanceFits : SacContractBalance.Fits value.amount) :
    (do
      let classic ← spendCredit (StellarAsset.classicContext ctx) asset state.classic issuer account amount
      creditExisting ctx {state with classic} owner value amount) =
    (do
      let debited ← StellarAsset.spend ctx state (.account account) amount
      StellarAsset.receive ctx debited (.contract owner) amount) := by
  rw [← spend_credit_matches ctx state asset issuer account amount assetRead creditAsset nonnegative fits safe]
  cases debit : spendCredit (StellarAsset.classicContext ctx) asset state.classic issuer account amount with
  | error why => rfl
  | ok classic =>
    have amountFits : SacContractBalance.Fits amount := by
      unfold SacContractBalance.Fits
      unfold fitsI64 SacClassic.maxI64 SacClassic.minI64 at fits
      omega
    exact credit_existing_matches ctx {state with classic} owner value amount found balanceFits amountFits

end NativeSacTrustline

#audit_soroban_theorem NativeSacTrustline.valid_liabilities_subtraction
#audit_soroban_theorem NativeSacTrustline.bounds_matches
#audit_soroban_theorem NativeSacTrustline.update_matches
#audit_soroban_theorem NativeSacTrustline.staged_write_fields
#audit_soroban_theorem NativeSacTrustline.credit_route_matches
#audit_soroban_theorem NativeSacTrustline.spend_credit_matches

#audit_soroban_theorem NativeSacTrustline.checked_add_i128_matches
#audit_soroban_theorem NativeSacTrustline.receive_existing_matches
#audit_soroban_theorem NativeSacTrustline.credit_existing_matches
#audit_soroban_theorem NativeSacTrustline.debit_credit_matches
