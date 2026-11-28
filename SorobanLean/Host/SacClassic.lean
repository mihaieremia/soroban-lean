import SorobanLean.Host.ContractId
import SorobanLean.Host.GuestStorage

namespace SorobanLean.Host.SacClassic

open SorobanLean.Wasm (Trap)

abbrev AccountId := BitVec 256

structure Liabilities where
  buying : Int := 0
  selling : Int := 0
  deriving DecidableEq, Repr

structure Sponsorship where
  sponsoring : UInt32 := 0
  sponsored : UInt32 := 0
  deriving DecidableEq, Repr

/-- Classic account fields observed by balance and issuer authorization operations. -/
structure Account where
  balance : Int
  flags : UInt32 := 0
  sequence : Int := 0
  subentries : UInt32 := 0
  liabilities : Option Liabilities := none
  sponsorship : Option Sponsorship := none
  deriving DecidableEq, Repr

structure Trustline where
  balance : Int
  limit : Int
  flags : UInt32 := 0
  liabilities : Option Liabilities := none
  deriving DecidableEq, Repr

inductive Key where
  | account (who : AccountId)
  | trustline (asset : ContractId.Asset) (who : AccountId)
  deriving DecidableEq, Repr

structure State where
  accounts : AccountId → Option Account := fun _ => none
  trustlines : ContractId.Asset → AccountId → Option Trustline := fun _ _ => none

structure Context where
  footprint : Key → Option Storage.Access := fun _ => none
  baseReserve : UInt32 := 0
  sequence : UInt32 := 0

def issuer : ContractId.Asset → Option AccountId
  | .native => none
  | .credit4 _ account | .credit12 _ account => some account

def isIssuer (asset : ContractId.Asset) (who : AccountId) : Bool := issuer asset == some who

def minI64 : Int := -(2 ^ 63)
def maxI64 : Int := 2 ^ 63 - 1

def fitsI64 (value : Int) : Prop := minI64 ≤ value ∧ value ≤ maxI64

instance (value : Int) : Decidable (fitsI64 value) := by
  unfold fitsI64
  infer_instance

def arithOverflow : Trap := .hostError 8 0
def invalidClassicEntry : Trap := .hostError 3 7
def missingAccount : Trap := .hostError 0 6
def balanceError : Trap := .hostError 0 10
def amountOverflow : Trap := .hostError 0 12
def missingTrustline : Trap := .hostError 0 13
def insufficientReserve : Trap := .hostError 0 14

def enforce (ctx : Context) (key : Key) (access : Storage.Access) : Except Trap Unit :=
  if access.permits (ctx.footprint key) then .ok ()
  else .error (GuestStorage.errorTrap .exceededLimit)

def findAccount (ctx : Context) (state : State) (who : AccountId) :
    Except Trap (Option Account) := do
  enforce ctx (.account who) .readOnly
  return state.accounts who

def readTrustline (ctx : Context) (asset : ContractId.Asset) (state : State) (who : AccountId) :
    Except Trap Trustline := do
  enforce ctx (.trustline asset who) .readOnly
  let some entry := state.trustlines asset who | throw missingTrustline
  return entry

def State.putAccount (state : State) (who : AccountId) (entry : Account) : State :=
  { state with accounts := fun other => if other = who then some entry else state.accounts other }

def State.putTrustline (state : State) (asset : ContractId.Asset) (who : AccountId)
    (entry : Trustline) : State :=
  { state with trustlines := fun otherAsset other =>
      if otherAsset = asset ∧ other = who then some entry else state.trustlines otherAsset other }

private def writeAccount (ctx : Context) (state : State) (who : AccountId) (entry : Account) :
    Except Trap State := do
  enforce ctx (.account who) .readWrite
  return state.putAccount who entry

private def writeTrustline (ctx : Context) (asset : ContractId.Asset) (state : State)
    (who : AccountId) (entry : Trustline) : Except Trap State := do
  enforce ctx (.trustline asset who) .readWrite
  return state.putTrustline asset who entry

private def checkedI64 (value : Int) : Except Trap Int :=
  if fitsI64 value then .ok value else .error arithOverflow

/-- Reserves include selling liabilities and net sponsorship when those extensions exist. -/
def accountBounds (ctx : Context) (entry : Account) : Except Trap (Int × Int) := do
  if entry.balance < 0 then throw invalidClassicEntry
  let entries : Int := 2 + entry.subentries.toNat
  let reserve : Int := ctx.baseReserve.toNat
  match entry.liabilities with
  | none => return (← checkedI64 (entries * reserve), maxI64)
  | some liabilities =>
    let entries := match entry.sponsorship with
      | none => entries
      | some sponsorship => entries + sponsorship.sponsoring.toNat - sponsorship.sponsored.toNat
    let reserved ← checkedI64 (entries * reserve)
    let minimum ← checkedI64 (reserved + liabilities.selling)
    let maximum ← checkedI64 (maxI64 - liabilities.buying)
    return (minimum, maximum)

def trustlineBounds (entry : Trustline) : Except Trap (Int × Int) := do
  if entry.balance < 0 then throw invalidClassicEntry
  match entry.liabilities with
  | none => return (0, entry.limit)
  | some liabilities =>
    if entry.limit < liabilities.buying then throw invalidClassicEntry
    return (liabilities.selling, ← checkedI64 (entry.limit - liabilities.buying))

def checkedBalance (value : Int) (bounds : Int × Int) : Except Trap Int :=
  if bounds.1 ≤ value ∧ value ≤ bounds.2 then .ok value else .error invalidClassicEntry

def changedBalance (value delta : Int) (bounds : Int × Int) : Except Trap Int :=
  let next := value + delta
  if fitsI64 next ∧ bounds.1 ≤ next ∧ next ≤ bounds.2 then .ok next else .error balanceError

def balance (ctx : Context) (asset : ContractId.Asset) (state : State)
    (who : AccountId) : Except Trap Int := do
  match issuer asset with
  | none =>
    let some entry ← findAccount ctx state who | throw missingAccount
    checkedBalance entry.balance (← accountBounds ctx entry)
  | some issuerId =>
    if issuerId = who then return maxI64
    let entry ← readTrustline ctx asset state who
    checkedBalance entry.balance (← trustlineBounds entry)

def authorized (ctx : Context) (asset : ContractId.Asset) (state : State)
    (who : AccountId) : Except Trap Bool := do
  match issuer asset with
  | none => return true
  | some issuerId =>
    if issuerId = who then return true
    let entry ← readTrustline ctx asset state who
    return (entry.flags &&& 1) != 0

private def issuerFlag (ctx : Context) (asset : ContractId.Asset) (state : State)
    (flag : UInt32) : Except Trap Bool := do
  let some issuerId := issuer asset | return false
  let some entry ← findAccount ctx state issuerId | throw (GuestStorage.errorTrap .missingValue)
  return (entry.flags &&& flag) != 0

def authRequired (ctx : Context) (asset : ContractId.Asset) (state : State) : Except Trap Bool :=
  issuerFlag ctx asset state 1

def authRevocable (ctx : Context) (asset : ContractId.Asset) (state : State) : Except Trap Bool :=
  issuerFlag ctx asset state 2

def clawbackEnabled (ctx : Context) (asset : ContractId.Asset) (state : State) : Except Trap Bool :=
  issuerFlag ctx asset state 8

/-- Create a receiving XLM account with the projected defaults from the native host. -/
def newAccount (ctx : Context) (delta : Int) : Except Trap Account := do
  if delta ≤ 0 then throw missingAccount
  if delta < 2 * (Int.ofNat ctx.baseReserve.toNat) then throw insufficientReserve
  if ctx.sequence.toNat > 2 ^ 31 - 1 then throw (.hostError 2 7)
  return { balance := delta, sequence := 2 ^ 32 * (Int.ofNat ctx.sequence.toNat) }

/-- Apply the signed classic amount after the SAC's address authorization check. -/
def applyDelta (ctx : Context) (asset : ContractId.Asset) (state : State)
    (who : AccountId) (delta : Int) : Except Trap State := do
  unless fitsI64 delta do throw amountOverflow
  match issuer asset with
  | none =>
    match ← findAccount ctx state who with
    | none => writeAccount ctx state who (← newAccount ctx delta)
    | some entry =>
      let next ← changedBalance entry.balance delta (← accountBounds ctx entry)
      writeAccount ctx state who { entry with balance := next }
  | some issuerId =>
    if issuerId = who then return state
    let entry ← readTrustline ctx asset state who
    let next ← changedBalance entry.balance delta (← trustlineBounds entry)
    writeTrustline ctx asset state who { entry with balance := next }

@[simp] theorem put_account_selected (state : State) (who : AccountId) (entry : Account) :
    (state.putAccount who entry).accounts who = some entry := by
  simp [State.putAccount]

theorem put_account_other (state : State) (who other : AccountId) (entry : Account)
    (different : other ≠ who) :
    (state.putAccount who entry).accounts other = state.accounts other := by
  simp [State.putAccount, different]

@[simp] theorem put_trustline_selected (state : State) (asset : ContractId.Asset)
    (who : AccountId) (entry : Trustline) :
    (state.putTrustline asset who entry).trustlines asset who = some entry := by
  simp [State.putTrustline]

theorem put_trustline_other (state : State) (asset otherAsset : ContractId.Asset)
    (who other : AccountId) (entry : Trustline) (different : otherAsset ≠ asset ∨ other ≠ who) :
    (state.putTrustline asset who entry).trustlines otherAsset other =
      state.trustlines otherAsset other := by
  cases different <;> simp_all [State.putTrustline]

theorem changed_balance_effect (balance delta next : Int) (bounds : Int × Int)
    (changed : changedBalance balance delta bounds = .ok next) :
    next = balance + delta ∧ fitsI64 next ∧ bounds.1 ≤ next ∧ next ≤ bounds.2 := by
  unfold changedBalance at changed
  dsimp only at changed
  split at changed
  · rename_i inBounds
    obtain rfl := Except.ok.inj changed.symm
    exact ⟨rfl, inBounds⟩
  · contradiction

theorem checked_balance_effect (value returned : Int) (bounds : Int × Int)
    (checked : checkedBalance value bounds = .ok returned) :
    returned = value ∧ bounds.1 ≤ returned ∧ returned ≤ bounds.2 := by
  unfold checkedBalance at checked
  split at checked
  · rename_i inBounds
    obtain rfl := Except.ok.inj checked.symm
    exact ⟨rfl, inBounds⟩
  · contradiction

theorem checked_delta_overflow (ctx : Context) (asset : ContractId.Asset) (state : State)
    (who : AccountId) (delta : Int) (overflow : ¬ fitsI64 delta) :
    applyDelta ctx asset state who delta = .error amountOverflow := by
  simp [applyDelta, overflow, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem credit_issuer_behavior (ctx : Context) (asset : ContractId.Asset) (state : State)
    (who : AccountId) (delta : Int) (same : issuer asset = some who) (fits : fitsI64 delta) :
    balance ctx asset state who = .ok maxI64 ∧
      authorized ctx asset state who = .ok true ∧
      applyDelta ctx asset state who delta = .ok state := by
  simp [balance, authorized, applyDelta, same, fits, Pure.pure, Except.pure]

theorem native_account_created (ctx : Context) (state : State) (who : AccountId)
    (delta : Int) (fits : fitsI64 delta) (positive : 0 < delta)
    (reserve : 2 * (Int.ofNat ctx.baseReserve.toNat) ≤ delta)
    (seqFits : ctx.sequence.toNat ≤ 2 ^ 31 - 1)
    (writable : ctx.footprint (.account who) = some .readWrite)
    (missing : state.accounts who = none) :
    applyDelta ctx .native state who delta = .ok
      (state.putAccount who { balance := delta, sequence := 2 ^ 32 * (Int.ofNat ctx.sequence.toNat) }) := by
  have enough : ¬ delta < 2 * (ctx.baseReserve.toNat : Int) := by
    exact Int.not_lt.mpr reserve
  simp [applyDelta, issuer, findAccount, writeAccount, newAccount, enforce, Storage.Access.permits,
    fits, writable, missing, Int.not_le.mpr positive, enough, Nat.not_lt.mpr seqFits,
    Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem native_missing_nonpositive (ctx : Context) (state : State) (who : AccountId)
    (delta : Int) (fits : fitsI64 delta) (nonpositive : delta ≤ 0)
    (readable : enforce ctx (.account who) .readOnly = .ok ())
    (missing : state.accounts who = none) :
    applyDelta ctx .native state who delta = .error missingAccount := by
  simp [applyDelta, issuer, findAccount, newAccount, fits, readable, missing, nonpositive,
    Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem native_account_changed (ctx : Context) (state : State) (who : AccountId)
    (entry : Account) (delta : Int) (bounds : Int × Int) (fits : fitsI64 delta)
    (writable : ctx.footprint (.account who) = some .readWrite)
    (found : state.accounts who = some entry)
    (checked : accountBounds ctx entry = .ok bounds)
    (within : fitsI64 (entry.balance + delta) ∧ bounds.1 ≤ entry.balance + delta ∧
      entry.balance + delta ≤ bounds.2) :
    applyDelta ctx .native state who delta = .ok
      (state.putAccount who { entry with balance := entry.balance + delta }) := by
  simp [applyDelta, issuer, findAccount, writeAccount, enforce, Storage.Access.permits,
    fits, writable, found, checked, changedBalance, within, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem credit_trustline_changed (ctx : Context) (asset : ContractId.Asset) (state : State)
    (issuerId who : AccountId) (entry : Trustline) (delta : Int) (bounds : Int × Int)
    (credit : issuer asset = some issuerId) (different : issuerId ≠ who) (fits : fitsI64 delta)
    (writable : ctx.footprint (.trustline asset who) = some .readWrite)
    (found : state.trustlines asset who = some entry)
    (checked : trustlineBounds entry = .ok bounds)
    (within : fitsI64 (entry.balance + delta) ∧ bounds.1 ≤ entry.balance + delta ∧
      entry.balance + delta ≤ bounds.2) :
    applyDelta ctx asset state who delta = .ok
      (state.putTrustline asset who { entry with balance := entry.balance + delta }) := by
  simp [applyDelta, readTrustline, writeTrustline, enforce, Storage.Access.permits, credit,
    different, fits, writable, found, checked, changedBalance, within, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

end SorobanLean.Host.SacClassic
