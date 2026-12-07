import SorobanLean.Host.ContractId
import SorobanLean.Host.Error
import SorobanLean.Host.Storage

namespace SorobanLean.Host.SacClassic

abbrev AccountId := BitVec 256

structure Liabilities where
  buying : Int := 0
  selling : Int := 0
  deriving DecidableEq, Repr

structure Sponsorship where
  sponsoring : UInt32 := 0
  sponsored : UInt32 := 0
  deriving DecidableEq, Repr

/-- Classic account fields observed by balance, issuer authorization, and authentication. -/
structure Account where
  balance : Int
  flags : UInt32 := 0
  sequence : Int := 0
  subentries : UInt32 := 0
  liabilities : Option Liabilities := none
  sponsorship : Option Sponsorship := none
  masterWeight : UInt8 := 0
  mediumThreshold : UInt8 := 0
  /-- The ordered projection of the ledger signer list onto Ed25519 keys. -/
  ed25519Signers : List (AccountId × UInt32) := []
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

def arithOverflow : HostError := .hostError 8 0
def invalidClassicEntry : HostError := .hostError 3 7
def operationNotSupported : HostError := .hostError 0 2
def missingAccount : HostError := .hostError 0 6
def balanceError : HostError := .hostError 0 10
def amountOverflow : HostError := .hostError 0 12
def missingTrustline : HostError := .hostError 0 13
def insufficientReserve : HostError := .hostError 0 14
def tooManySubentries : HostError := .hostError 0 15

def enforce (ctx : Context) (key : Key) (access : Storage.Access) : Except HostError Unit :=
  if access.permits (ctx.footprint key) then .ok () else .error (HostError.ofStorageError .exceededLimit)

def findAccount (ctx : Context) (state : State) (who : AccountId) : Except HostError (Option Account) := do
  enforce ctx (.account who) .readOnly; return state.accounts who

def readTrustline (ctx : Context) (asset : ContractId.Asset) (state : State) (who : AccountId) :
    Except HostError Trustline := do
  enforce ctx (.trustline asset who) .readOnly
  let some entry := state.trustlines asset who | throw missingTrustline
  return entry

def State.putAccount (state : State) (who : AccountId) (entry : Account) : State :=
  { state with accounts := fun other => if other = who then some entry else state.accounts other }

def State.putTrustline (state : State) (asset : ContractId.Asset) (who : AccountId) (entry : Trustline) : State :=
  { state with trustlines := fun otherAsset other =>
      if otherAsset = asset ∧ other = who then some entry else state.trustlines otherAsset other }

private def writeAccount (ctx : Context) (state : State) (who : AccountId) (entry : Account) : Except HostError State := do
  enforce ctx (.account who) .readWrite; return state.putAccount who entry

private def writeTrustline (ctx : Context) (asset : ContractId.Asset) (state : State)
    (who : AccountId) (entry : Trustline) : Except HostError State := do
  enforce ctx (.trustline asset who) .readWrite; return state.putTrustline asset who entry

private def checkedI64 (value : Int) : Except HostError Int :=
  if fitsI64 value then .ok value else .error arithOverflow

/-- Reserves include selling liabilities and net sponsorship when those extensions exist. -/
def accountBounds (ctx : Context) (entry : Account) : Except HostError (Int × Int) := do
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

def trustlineBounds (entry : Trustline) : Except HostError (Int × Int) := do
  if entry.balance < 0 then throw invalidClassicEntry
  match entry.liabilities with
  | none => return (0, entry.limit)
  | some liabilities =>
    if entry.limit < liabilities.buying then throw invalidClassicEntry
    return (liabilities.selling, ← checkedI64 (entry.limit - liabilities.buying))

def checkedBalance (value : Int) (bounds : Int × Int) : Except HostError Int :=
  if bounds.1 ≤ value ∧ value ≤ bounds.2 then .ok value else .error invalidClassicEntry

def changedBalance (value delta : Int) (bounds : Int × Int) : Except HostError Int :=
  let next := value + delta
  if fitsI64 next ∧ bounds.1 ≤ next ∧ next ≤ bounds.2 then .ok next else .error balanceError

def balance (ctx : Context) (asset : ContractId.Asset) (state : State)
    (who : AccountId) : Except HostError Int := do
  match issuer asset with
  | none =>
    let some entry ← findAccount ctx state who | throw missingAccount
    checkedBalance entry.balance (← accountBounds ctx entry)
  | some issuerId =>
    if issuerId = who then return maxI64
    let entry ← readTrustline ctx asset state who
    checkedBalance entry.balance (← trustlineBounds entry)

def authorized (ctx : Context) (asset : ContractId.Asset) (state : State)
    (who : AccountId) : Except HostError Bool := do
  match issuer asset with
  | none => return true
  | some issuerId =>
    if issuerId = who then return true
    let entry ← readTrustline ctx asset state who
    return (entry.flags &&& 1) != 0

private def issuerFlag (ctx : Context) (asset : ContractId.Asset) (state : State)
    (flag : UInt32) : Except HostError Bool := do
  let some issuerId := issuer asset | return false
  let some entry ← findAccount ctx state issuerId | throw (HostError.ofStorageError .missingValue)
  return (entry.flags &&& flag) != 0

def authRequired (ctx : Context) (asset : ContractId.Asset) (state : State) : Except HostError Bool :=
  issuerFlag ctx asset state 1

def authRevocable (ctx : Context) (asset : ContractId.Asset) (state : State) : Except HostError Bool :=
  issuerFlag ctx asset state 2

def clawbackEnabled (ctx : Context) (asset : ContractId.Asset) (state : State) : Except HostError Bool :=
  issuerFlag ctx asset state 8

/-- Create a receiving XLM account with the projected defaults from the native host. -/
def newAccount (ctx : Context) (delta : Int) : Except HostError Account := do
  if delta ≤ 0 then throw missingAccount
  if delta < 2 * (Int.ofNat ctx.baseReserve.toNat) then throw insufficientReserve
  if ctx.sequence.toNat > 2 ^ 31 - 1 then throw (.hostError 2 7)
  return { balance := delta, sequence := 2 ^ 32 * (Int.ofNat ctx.sequence.toNat), masterWeight := 1 }

/-- Apply the signed classic amount after the SAC's address authorization check. -/
def applyDelta (ctx : Context) (asset : ContractId.Asset) (state : State)
    (who : AccountId) (delta : Int) : Except HostError State := do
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

private def trustIssuer (asset : ContractId.Asset) (who : AccountId) :
    Except HostError AccountId := do
  let some issuerId := issuer asset | throw operationNotSupported
  if issuerId = who then throw operationNotSupported
  return issuerId

def setAuthorizedFlags (flags : UInt32) (allow : Bool) : UInt32 :=
  if allow then (flags &&& ~~~(2 : UInt32)) ||| 1
  else (flags &&& ~~~(1 : UInt32)) ||| 2

/-- Update the authorization flags after checking the administrator and revocability. -/
def setAuthorized (ctx : Context) (asset : ContractId.Asset) (state : State) (who : AccountId)
    (allow : Bool) : Except HostError State := do
  let _ ← trustIssuer asset who
  let entry ← readTrustline ctx asset state who
  if ((entry.flags &&& 1) != 0) = allow then return state
  writeTrustline ctx asset state who { entry with flags := setAuthorizedFlags entry.flags allow }

def checkClawbackable (ctx : Context) (asset : ContractId.Asset) (state : State)
    (who : AccountId) : Except HostError Unit := do
  let _ ← trustIssuer asset who
  let entry ← readTrustline ctx asset state who
  if (entry.flags &&& 4) = 0 then throw balanceError

/-- Check if trustline creation is needed before requiring the account's authorization. -/
def trustRequired (ctx : Context) (asset : ContractId.Asset) (state : State)
    (who : AccountId) : Except HostError Bool := do
  let _ ← trustIssuer asset who
  enforce ctx (.trustline asset who) .readOnly
  return (state.trustlines asset who).isNone

def newTrustlineFlags (issuerFlags : UInt32) : UInt32 :=
  (if issuerFlags &&& 1 = 0 then 1 else 0) |||
    (if issuerFlags &&& 8 = 0 then 0 else 4)

/-- Create a trustline after checking that the entry is absent and the account has authorized it. -/
def createTrustline (ctx : Context) (asset : ContractId.Asset) (state : State)
    (who : AccountId) : Except HostError State := do
  let issuerId ← trustIssuer asset who
  let some issuerAccount ← findAccount ctx state issuerId
    | throw (HostError.ofStorageError .missingValue)
  let some account ← findAccount ctx state who | throw missingAccount
  if account.subentries ≥ 1000 then throw tooManySubentries
  let (minimum, _) ← accountBounds ctx account
  let reserve ← checkedI64 (minimum + ctx.baseReserve.toNat)
  if account.balance < reserve then throw insufficientReserve
  let updated ← writeTrustline ctx asset state who
    { balance := 0, limit := maxI64, flags := newTrustlineFlags issuerAccount.flags }
  writeAccount ctx updated who { account with subentries := account.subentries + 1 }

@[simp] theorem put_account_selected (state : State) (who : AccountId) (entry : Account) :
    (state.putAccount who entry).accounts who = some entry := by simp [State.putAccount]

theorem put_account_other (state : State) (who other : AccountId) (entry : Account) (different : other ≠ who) :
    (state.putAccount who entry).accounts other = state.accounts other := by simp [State.putAccount, different]

@[simp] theorem put_trustline_selected (state : State) (asset : ContractId.Asset) (who : AccountId) (entry : Trustline) :
    (state.putTrustline asset who entry).trustlines asset who = some entry := by simp [State.putTrustline]

theorem put_trustline_other (state : State) (asset otherAsset : ContractId.Asset)
    (who other : AccountId) (entry : Trustline) (different : otherAsset ≠ asset ∨ other ≠ who) :
    (state.putTrustline asset who entry).trustlines otherAsset other = state.trustlines otherAsset other := by
  cases different <;> simp_all [State.putTrustline]

theorem changed_balance_effect (balance delta next : Int) (bounds : Int × Int)
    (changed : changedBalance balance delta bounds = .ok next) :
    next = balance + delta ∧ fitsI64 next ∧ bounds.1 ≤ next ∧ next ≤ bounds.2 := by
  unfold changedBalance at changed; dsimp only at changed; split at changed <;> cases changed; exact ⟨rfl, ‹_›⟩

theorem checked_balance_effect (value returned : Int) (bounds : Int × Int)
    (checked : checkedBalance value bounds = .ok returned) :
    returned = value ∧ bounds.1 ≤ returned ∧ returned ≤ bounds.2 := by
  unfold checkedBalance at checked; split at checked <;> cases checked; exact ⟨rfl, ‹_›⟩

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
      (state.putAccount who { balance := delta, sequence := 2 ^ 32 * (Int.ofNat ctx.sequence.toNat), masterWeight := 1 }) := by
  have enough : ¬ delta < 2 * (ctx.baseReserve.toNat : Int) := Int.not_lt.mpr reserve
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

theorem set_authorized_flags (flags : UInt32) (allow : Bool) :
    let updated := setAuthorizedFlags flags allow
    ((updated &&& 1) != 0) = allow ∧
    ((updated &&& 2) != 0) = !allow ∧
    updated &&& ~~~(3 : UInt32) = flags &&& ~~~(3 : UInt32) := by
  cases allow <;>
    simp [setAuthorizedFlags, ← UInt32.toBitVec_inj, BitVec.and_or_distrib_right, BitVec.and_assoc,
      BitVec.or_eq_zero_iff, show 2#32 &&& 1#32 = 0#32 by decide,
      show 1#32 &&& 2#32 = 0#32 by decide]

theorem set_authorized_unchanged (ctx : Context) (asset : ContractId.Asset) (state : State)
    (issuerId who : AccountId) (allow : Bool) (entry : Trustline)
    (credit : issuer asset = some issuerId) (different : issuerId ≠ who)
    (found : readTrustline ctx asset state who = .ok entry) (same : ((entry.flags &&& 1) != 0) = allow) :
    setAuthorized ctx asset state who allow = .ok state := by
  simp [setAuthorized, trustIssuer, credit, different, found, same, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem set_authorized_changes_flags (ctx : Context) (asset : ContractId.Asset) (state : State)
    (issuerId who : AccountId) (allow : Bool) (entry : Trustline)
    (credit : issuer asset = some issuerId) (different : issuerId ≠ who)
    (found : readTrustline ctx asset state who = .ok entry)
    (changed : ((entry.flags &&& 1) != 0) ≠ allow)
    (writable : enforce ctx (.trustline asset who) .readWrite = .ok ()) :
    setAuthorized ctx asset state who allow =
      .ok (state.putTrustline asset who { entry with flags := setAuthorizedFlags entry.flags allow }) := by
  simp [setAuthorized, trustIssuer, credit, different, found, changed, writeTrustline,
    writable, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem check_clawbackable_issuer (ctx : Context) (asset : ContractId.Asset) (state : State)
    (who : AccountId) (same : issuer asset = some who) :
    checkClawbackable ctx asset state who = .error operationNotSupported := by
  simp [checkClawbackable, trustIssuer, same, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem check_clawbackable_flag (ctx : Context) (asset : ContractId.Asset) (state : State)
    (issuerId who : AccountId) (entry : Trustline)
    (credit : issuer asset = some issuerId) (different : issuerId ≠ who)
    (found : readTrustline ctx asset state who = .ok entry) :
    checkClawbackable ctx asset state who = if entry.flags &&& 4 = 0 then .error balanceError else .ok () := by
  by_cases flag : entry.flags &&& 4 = 0 <;>
    simp [checkClawbackable, trustIssuer, credit, different, found, flag, Bind.bind, Except.bind,
      Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem trust_required_existing (ctx : Context) (asset : ContractId.Asset) (state : State)
    (issuerId who : AccountId) (entry : Trustline)
    (credit : issuer asset = some issuerId) (different : issuerId ≠ who)
    (allowed : enforce ctx (.trustline asset who) .readOnly = .ok ()) (found : state.trustlines asset who = some entry) :
    trustRequired ctx asset state who = .ok false := by
  simp [trustRequired, trustIssuer, credit, different, allowed, found, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem trust_required_missing (ctx : Context) (asset : ContractId.Asset) (state : State)
    (issuerId who : AccountId) (credit : issuer asset = some issuerId) (different : issuerId ≠ who)
    (allowed : enforce ctx (.trustline asset who) .readOnly = .ok ()) (missing : state.trustlines asset who = none) :
    trustRequired ctx asset state who = .ok true := by
  simp [trustRequired, trustIssuer, credit, different, allowed, missing, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem new_trustline_flags (flags : UInt32) :
    let added := newTrustlineFlags flags
    ((added &&& 1) != 0) = (flags &&& 1 == 0) ∧
    ((added &&& 4) != 0) = (flags &&& 8 != 0) := by
  by_cases required : flags &&& 1 = 0 <;> by_cases clawback : flags &&& 8 = 0 <;>
    simp [newTrustlineFlags, required, clawback]

theorem create_trustline_effect (ctx : Context) (asset : ContractId.Asset) (state : State)
    (issuerId who : AccountId) (issuerAccount account : Account) (minimum maximum : Int)
    (credit : issuer asset = some issuerId) (different : issuerId ≠ who)
    (issuerFound : findAccount ctx state issuerId = .ok (some issuerAccount))
    (accountFound : findAccount ctx state who = .ok (some account))
    (small : account.subentries < 1000)
    (bounds : accountBounds ctx account = .ok (minimum, maximum))
    (reserveFits : fitsI64 (minimum + ctx.baseReserve.toNat))
    (enough : minimum + ctx.baseReserve.toNat ≤ account.balance)
    (writeTrust : enforce ctx (.trustline asset who) .readWrite = .ok ())
    (writeAccountAllowed : enforce ctx (.account who) .readWrite = .ok ()) :
    createTrustline ctx asset state who =
      .ok ((state.putTrustline asset who
          { balance := 0, limit := maxI64, flags := newTrustlineFlags issuerAccount.flags }).putAccount
        who { account with subentries := account.subentries + 1 }) := by
  simp [createTrustline, trustIssuer, credit, different, issuerFound, accountFound,
    UInt32.not_le.mpr small, bounds, checkedI64, reserveFits, Int.not_lt.mpr enough, writeTrust,
    writeAccountAllowed, writeTrustline, writeAccount, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem bind_ok {ε α β : Type} {act : Except ε α} {f : α → Except ε β} {v : β}
    (h : act >>= f = .ok v) : ∃ a, act = .ok a ∧ f a = .ok v := by
  cases act with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

private theorem enforce_read_of_write {ctx : Context} {key : Key}
    (h : enforce ctx key .readWrite = .ok ()) : enforce ctx key .readOnly = .ok () := by
  unfold enforce at h ⊢
  cases hfp : ctx.footprint key with
  | none => simp [hfp, Storage.Access.permits] at h
  | some a => cases a <;> simp_all [Storage.Access.permits]

private theorem write_account_ok {ctx : Context} {state next : State} {who : AccountId} {entry : Account}
    (h : writeAccount ctx state who entry = .ok next) :
    enforce ctx (.account who) .readWrite = .ok () ∧ next = state.putAccount who entry := by
  obtain ⟨⟨⟩, he, hr⟩ := bind_ok h; cases hr; exact ⟨he, rfl⟩

private theorem write_trustline_ok {ctx : Context} {asset : ContractId.Asset} {state next : State}
    {who : AccountId} {entry : Trustline} (h : writeTrustline ctx asset state who entry = .ok next) :
    enforce ctx (.trustline asset who) .readWrite = .ok () ∧ next = state.putTrustline asset who entry := by
  obtain ⟨⟨⟩, he, hr⟩ := bind_ok h; cases hr; exact ⟨he, rfl⟩

private theorem applyDelta_fits {ctx asset state who delta next} (h : applyDelta ctx asset state who delta = .ok next) :
    fitsI64 delta := by
  by_cases hf : fitsI64 delta; exact hf
  simp [applyDelta, hf, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h

theorem apply_delta_self_roundtrip (ctx : Context) (asset : ContractId.Asset)
    (state spent received : State) (who : AccountId) (quantity : Int) (nonneg : 0 ≤ quantity)
    (hSpend : applyDelta ctx asset state who (-quantity) = .ok spent)
    (hReceive : applyDelta ctx asset spent who quantity = .ok received) :
    received = state := by
  have hF1 := applyDelta_fits hSpend; have hF2 := applyDelta_fits hReceive
  unfold applyDelta at hSpend hReceive; simp only [hF1, hF2, ↓reduceIte] at hSpend hReceive
  cases hIss : issuer asset with
  | none =>
    simp only [hIss] at hSpend hReceive
    obtain ⟨_ | entry, hFind1, hSpend⟩ := bind_ok hSpend
    · obtain ⟨_, hNew, _⟩ := bind_ok hSpend
      simp [newAccount, Int.neg_nonpos_of_nonneg nonneg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hNew
    · obtain ⟨_, _, hSpend⟩ := bind_ok hSpend; obtain ⟨midBal, hChg1, hSpend⟩ := bind_ok hSpend
      obtain ⟨hWr1, rfl⟩ := write_account_ok hSpend
      have hFind2 : findAccount ctx (state.putAccount who { entry with balance := midBal }) who =
          .ok (some { entry with balance := midBal }) := by
        simp [findAccount, enforce_read_of_write hWr1, Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [hFind2] at hReceive; simp only [Bind.bind, Except.bind] at hReceive
      obtain ⟨_, _, hReceive⟩ := bind_ok hReceive; obtain ⟨endBal, hChg2, hReceive⟩ := bind_ok hReceive
      obtain ⟨_, rfl⟩ := write_account_ok hReceive
      have hMid := (changed_balance_effect _ _ _ _ hChg1).1; have hEnd := (changed_balance_effect _ _ _ _ hChg2).1
      rw [show endBal = entry.balance by omega]
      obtain ⟨_, _, hR1⟩ := bind_ok hFind1
      have hAcc : state.accounts who = some entry := Except.ok.inj hR1
      cases state; simp only [State.putAccount, State.mk.injEq, and_true] at hAcc ⊢
      funext other; by_cases h : other = who <;> simp [h, hAcc]
  | some issuerId =>
    simp only [hIss] at hSpend hReceive
    by_cases hSame : issuerId = who
    · simp only [hSame, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hSpend hReceive
      exact hReceive.symm.trans hSpend.symm
    · simp only [hSame, ↓reduceIte] at hSpend hReceive
      obtain ⟨entry, hRead1, hSpend⟩ := bind_ok hSpend
      obtain ⟨_, _, hSpend⟩ := bind_ok hSpend; obtain ⟨midBal, hChg1, hSpend⟩ := bind_ok hSpend
      obtain ⟨hWr1, rfl⟩ := write_trustline_ok hSpend
      have hRead2 : readTrustline ctx asset (state.putTrustline asset who { entry with balance := midBal }) who =
          .ok { entry with balance := midBal } := by
        simp [readTrustline, enforce_read_of_write hWr1, Bind.bind, Except.bind, Pure.pure, Except.pure]
      rw [hRead2] at hReceive; simp only [Bind.bind, Except.bind] at hReceive
      obtain ⟨_, _, hReceive⟩ := bind_ok hReceive; obtain ⟨endBal, hChg2, hReceive⟩ := bind_ok hReceive
      obtain ⟨_, rfl⟩ := write_trustline_ok hReceive
      have hMid := (changed_balance_effect _ _ _ _ hChg1).1; have hEnd := (changed_balance_effect _ _ _ _ hChg2).1
      rw [show endBal = entry.balance by omega]
      obtain ⟨_, _, hR1⟩ := bind_ok hRead1
      have hTl : state.trustlines asset who = some entry := by
        cases hOpt : state.trustlines asset who <;>
          simp_all [Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]
      cases state; simp only [State.putTrustline, State.mk.injEq, true_and] at hTl ⊢
      funext oa o; by_cases hoa : oa = asset ∧ o = who <;> simp_all

theorem balance_nonneg {ctx : Context} {asset : ContractId.Asset} {state : State}
    {who : AccountId} {b : Int} (h : balance ctx asset state who = .ok b) : 0 ≤ b := by
  unfold balance at h
  cases hIss : issuer asset <;> simp only [hIss] at h
  · obtain ⟨_ | entry, _, h⟩ := bind_ok h; · contradiction
    obtain ⟨_, hB, h⟩ := bind_ok h
    by_cases hNeg : entry.balance < 0 <;>
      simp [accountBounds, hNeg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hB
    have := (checked_balance_effect _ _ _ h).1; omega
  · split at h
    · cases h; decide
    · obtain ⟨entry, _, h⟩ := bind_ok h; obtain ⟨_, hB, h⟩ := bind_ok h
      by_cases hNeg : entry.balance < 0 <;>
        simp [trustlineBounds, hNeg, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at hB
      have := (checked_balance_effect _ _ _ h).1; omega

end SorobanLean.Host.SacClassic
