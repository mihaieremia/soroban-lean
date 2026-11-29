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

end NativeSacTrustline

#audit_soroban_theorem NativeSacTrustline.valid_liabilities_subtraction
#audit_soroban_theorem NativeSacTrustline.bounds_matches
#audit_soroban_theorem NativeSacTrustline.update_matches
#audit_soroban_theorem NativeSacTrustline.staged_write_fields
#audit_soroban_theorem NativeSacTrustline.credit_route_matches
#audit_soroban_theorem NativeSacTrustline.spend_credit_matches
