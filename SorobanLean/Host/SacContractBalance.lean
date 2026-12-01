import SorobanLean.Host.GuestLedger

namespace SorobanLean.Host.SacContractBalance

open SorobanLean.Wasm (Trap)
open GuestLedger (FrameStore StorageContext)

abbrev IssuerFlag := Unit → Except Trap Bool

def balanceThreshold : UInt32 := 29 * 17280
def balanceExtension : UInt32 := 30 * 17280

def key (owner : Auth.ContractId) : RuntimeVal :=
  .vector [.symbol "Balance".toUTF8, .contractAddress owner]

theorem key_injective {first second : Auth.ContractId} (same : key first = key second) :
    first = second := by
  simpa [key] using same

/-- Mathematical signed amount and the flags in SAC's persistent BalanceValue. -/
structure BalanceValue where
  amount : Int
  authorized : Bool
  clawback : Bool
  deriving DecidableEq, Repr

def Fits (amount : Int) : Prop := -(2 ^ 127 : Int) ≤ amount ∧ amount < 2 ^ 127

instance (amount : Int) : Decidable (Fits amount) := by unfold Fits; infer_instance

/-- The native contracttype derives a ScMap with field names in ascending order. -/
def encode (balance : BalanceValue) : RuntimeVal :=
  .map [(.symbol "amount".toUTF8, .int128 .signed (BitVec.ofInt 128 balance.amount)),
    (.symbol "authorized".toUTF8, .bool balance.authorized),
    (.symbol "clawback".toUTF8, .bool balance.clawback)]

private def checkField (name : String) : RuntimeVal → Except Trap Unit
  | .symbol bytes =>
    if bytes = name.toUTF8 then .ok () else .error (.hostError 4 2)
  | _ => .error GuestObjects.unexpectedType

def decode (value : RuntimeVal) : Except Trap BalanceValue := do
  let .map fields := value | throw GuestObjects.unexpectedType
  let [(a, amount), (b, authorized), (c, clawback)] := fields | throw (.hostError 4 9)
  checkField "amount" a
  checkField "authorized" b
  checkField "clawback" c
  let .int128 .signed amount := amount | throw GuestObjects.unexpectedType
  let .bool authorized := authorized | throw GuestObjects.unexpectedType
  let .bool clawback := clawback | throw GuestObjects.unexpectedType
  return ⟨amount.toInt, authorized, clawback⟩

@[simp] theorem decode_encode (value : BalanceValue) (fits : Fits value.amount) :
    decode (encode value) = .ok value := by
  have amount : (BitVec.ofInt 128 value.amount).toInt = value.amount :=
    BitVec.toInt_ofInt_eq_self (by decide) fits.1 fits.2
  cases value
  simp_all [encode, decode, checkField, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- The model sees entries after footprint formation and ledger restoration. -/
def readRaw (ctx : StorageContext) (store : FrameStore) (owner : Auth.ContractId) :
    Except Trap (Option RuntimeVal) := do
  let slot := ctx.slot .persistent (key owner)
  (Storage.enforce ctx slot .readOnly).mapError GuestStorage.errorTrap
  return (Storage.valueAt store slot).map (·.value)

def read (ctx : StorageContext) (store : FrameStore) (owner : Auth.ContractId) :
    Except Trap (Option BalanceValue) := do
  (← readRaw ctx store owner).mapM decode

def extend (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner : Auth.ContractId) : Except Trap FrameStore :=
  (Storage.extendContractDataTtl ctx store time .persistent (key owner)
    balanceThreshold balanceExtension).mapError GuestStorage.errorTrap

def balance (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner : Auth.ContractId) : Except Trap (Int × FrameStore) := do
  match ← readRaw ctx store owner with
  | none => return (0, store)
  | some raw =>
    let next ← extend ctx time store owner
    let value ← decode raw
    return (value.amount, next)

def authorized (ctx : StorageContext) (store : FrameStore) (owner : Auth.ContractId)
    (authRequired : IssuerFlag) : Except Trap Bool := do
  match ← read ctx store owner with
  | none => return !(← authRequired ())
  | some value => return value.authorized

private def write (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner : Auth.ContractId) (value : BalanceValue) : Except Trap FrameStore := do
  let updated ← (Storage.putContractData ctx store .persistent (key owner)
    ⟨encode value, none⟩).mapError GuestStorage.errorTrap
  extend ctx time updated owner

/-- A new entry starts at zero and inherits the issuer's clawback flag. -/
def setAuthorized (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner : Auth.ContractId) (allow : Bool) (clawbackEnabled : IssuerFlag) :
    Except Trap FrameStore := do
  let value ← match ← read ctx store owner with
    | some existing => pure { existing with authorized := allow }
    | none => (clawbackEnabled ()).map fun flag => (⟨0, allow, flag⟩ : BalanceValue)
  write ctx time store owner value

def checkClawbackable (ctx : StorageContext) (store : FrameStore) (owner : Auth.ContractId) :
    Except Trap Unit := do
  let some value ← read ctx store owner | throw (.hostError 0 10)
  unless value.clawback do throw (.hostError 0 10)

private def requireAuthorized (ctx : StorageContext) (store : FrameStore) (owner : Auth.ContractId)
    (authRequired : IssuerFlag) : Except Trap Unit := do
  unless ← authorized ctx store owner authRequired do throw (.hostError 0 11)

def spendWithoutAuthorization (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner : Auth.ContractId) (amount : Int) : Except Trap FrameStore := do
  match ← read ctx store owner with
  | none =>
    if amount > 0 then throw (.hostError 0 10)
    else return store
  | some value =>
    if value.amount < amount then throw (.hostError 0 10)
    let updated := value.amount - amount
    if Fits updated then write ctx time store owner { value with amount := updated }
    else throw (.hostError 0 12)

def spend (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner : Auth.ContractId) (amount : Int) (authRequired : IssuerFlag) :
    Except Trap FrameStore := do
  requireAuthorized ctx store owner authRequired
  spendWithoutAuthorization ctx time store owner amount

def receive (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner : Auth.ContractId) (amount : Int) (authRequired clawbackEnabled : IssuerFlag) :
    Except Trap FrameStore := do
  requireAuthorized ctx store owner authRequired
  let value ← match ← read ctx store owner with
    | none => (clawbackEnabled ()).map fun flag => (⟨0, true, flag⟩ : BalanceValue)
    | some value => pure value
  let updated := value.amount + amount
  if Fits updated then write ctx time store owner { value with amount := updated }
  else throw (.hostError 0 12)

theorem balance_missing (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner : Auth.ContractId) (missing : readRaw ctx store owner = .ok none) :
    balance ctx time store owner = .ok (0, store) := by
  simp [balance, missing, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem balance_present (ctx : StorageContext) (time : Storage.LedgerTime) (store next : FrameStore)
    (owner : Auth.ContractId) (raw : RuntimeVal) (value : BalanceValue)
    (found : readRaw ctx store owner = .ok (some raw)) (decoded : decode raw = .ok value)
    (extended : extend ctx time store owner = .ok next) :
    balance ctx time store owner = .ok (value.amount, next) := by
  simp [balance, found, decoded, extended, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem read_outside_footprint (ctx : StorageContext) (store : FrameStore) (owner : Auth.ContractId)
    (outside : ctx.footprint (ctx.slot .persistent (key owner)) = none) :
    readRaw ctx store owner = .error (.hostError 3 5) := by
  have denied := Storage.enforce_ledger_outside_footprint ctx
    (ctx.slot .persistent (key owner)) .readOnly (by simp [Storage.Context.slot]) outside
  simp [readRaw, denied, GuestStorage.errorTrap, Bind.bind, Except.bind, Except.mapError]

theorem authorized_missing (ctx : StorageContext) (store : FrameStore) (owner : Auth.ContractId)
    (authRequired : IssuerFlag) (missing : read ctx store owner = .ok none) :
    authorized ctx store owner authRequired = (authRequired ()).map (!·) := by
  cases issuer : authRequired () <;>
    simp [authorized, missing, issuer, Bind.bind, Except.bind, Except.map, Pure.pure, Except.pure]

theorem authorized_present (ctx : StorageContext) (store : FrameStore) (owner : Auth.ContractId)
    (authRequired : IssuerFlag) (value : BalanceValue) (found : read ctx store owner = .ok (some value)) :
    authorized ctx store owner authRequired = .ok value.authorized := by
  simp [authorized, found, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem spend_deauthorized (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner : Auth.ContractId) (amount : Int) (authRequired : IssuerFlag)
    (denied : authorized ctx store owner authRequired = .ok false) :
    spend ctx time store owner amount authRequired = .error (.hostError 0 11) := by
  simp [spend, requireAuthorized, denied, Bind.bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

theorem receive_deauthorized (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner : Auth.ContractId) (amount : Int) (authRequired clawbackEnabled : IssuerFlag)
    (denied : authorized ctx store owner authRequired = .ok false) :
    receive ctx time store owner amount authRequired clawbackEnabled =
      .error (.hostError 0 11) := by
  simp [receive, requireAuthorized, denied, Bind.bind, Except.bind,
    throw, throwThe, MonadExceptOf.throw]

theorem spend_missing (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner : Auth.ContractId) (amount : Int) (missing : read ctx store owner = .ok none) :
    spendWithoutAuthorization ctx time store owner amount =
      if amount > 0 then .error (.hostError 0 10) else .ok store := by
  by_cases positive : amount > 0 <;>
    simp [spendWithoutAuthorization, missing, positive, Bind.bind, Except.bind,
      Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

private theorem extend_result (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : FrameStore) (owner : Auth.ContractId)
    (success : extend ctx time store owner = .ok next) :
    Storage.extendContractDataTtl ctx store time .persistent (key owner)
      balanceThreshold balanceExtension = .ok next := by
  unfold extend at success
  cases observed : Storage.extendContractDataTtl ctx store time .persistent (key owner)
      balanceThreshold balanceExtension <;> simp_all [Except.mapError]

theorem extend_effect (ctx : StorageContext) (time : Storage.LedgerTime) (store next : FrameStore)
    (owner : Auth.ContractId) (success : extend ctx time store owner = .ok next) :
    let slot := ctx.slot .persistent (key owner)
    Storage.valueAt next slot = Storage.valueAt store slot ∧
      ∃ old final, Storage.ttlAt store slot = some old ∧ Storage.ttlAt next slot = some final ∧
        old.toNat ≤ final.toNat := by
  have extended := extend_result ctx time store next owner success
  rw [Storage.extend_contract_data_ttl_spec] at extended
  have ordered : ¬ balanceExtension.toNat < balanceThreshold.toNat := by decide
  simp only [reduceCtorEq, ↓reduceIte, ordered] at extended
  cases prepared : Storage.prepareTtl ctx store time (ctx.slot .persistent (key owner))
      balanceExtension with
  | error why => simp [prepared, Except.map] at extended
  | ok entry =>
    have oldEntry := Storage.prepare_ttl_entry _ _ _ _ _ _ prepared
    simp only [prepared, Except.map, Except.ok.injEq] at extended
    dsimp only
    split at extended
    · subst next
      rw [Storage.valueAt, Storage.apply_ttl_at_slot _ _ _ _ oldEntry]
      rw [Storage.valueAt, oldEntry]
      let deadline := UInt32.ofNat (min (time.sequence.toNat + balanceExtension.toNat)
        time.maxLiveUntil.toNat)
      let final := if entry.liveUntil.toNat < deadline.toNat then deadline else entry.liveUntil
      refine ⟨rfl, entry.liveUntil, final, ?_, ?_, ?_⟩
      · simp [Storage.ttlAt, oldEntry]
      · simp [Storage.ttlAt, Storage.apply_ttl_at_slot _ _ _ _ oldEntry, final, deadline]
      · unfold final
        split <;> omega
    · subst next
      refine ⟨rfl, entry.liveUntil, entry.liveUntil, ?_, ?_, Nat.le_refl _⟩ <;>
        simp [Storage.ttlAt, oldEntry]

private theorem write_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : FrameStore) (owner : Auth.ContractId) (value : BalanceValue)
    (success : write ctx time store owner value = .ok next) :
    let slot := ctx.slot .persistent (key owner)
    Storage.valueAt next slot = some ⟨encode value, none⟩ ∧
      ∀ other, other ≠ slot → next other = store other := by
  unfold write at success
  cases put : Storage.putContractData ctx store .persistent (key owner) ⟨encode value, none⟩ with
  | error why => simp [put, Except.mapError, Bind.bind, Except.bind] at success
  | ok written =>
    simp [put, Except.mapError, Bind.bind, Except.bind] at success
    obtain ⟨updated, _, unchanged⟩ := Storage.put_contract_data_effect _ _ _ _ _ _ put
    obtain ⟨dataPreserved, _⟩ := extend_effect ctx time written next owner success
    refine ⟨dataPreserved.trans updated, ?_⟩
    intro other notBalance
    have extended := extend_result ctx time written next owner success
    exact (Storage.extend_contract_data_ttl_other_slot _ _ _ _ _ _ _ _ extended _ notBalance).trans
      (unchanged other notBalance)

/-- A successful balance debit only changes the owner's SAC balance slot. -/
theorem spend_preserves_other_slot (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : FrameStore) (owner : Auth.ContractId) (quantity : Int) (authRequired : IssuerFlag)
    (success : spend ctx time store owner quantity authRequired = .ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal) (outside : slot ≠ ctx.slot .persistent (key owner)) :
    next slot = store slot := by
  cases allowed : requireAuthorized ctx store owner authRequired with
  | error error => simp [spend, allowed, Bind.bind, Except.bind] at success
  | ok approved =>
    cases found : read ctx store owner with
    | error error =>
      simp [spend, spendWithoutAuthorization, allowed, found, Bind.bind, Except.bind] at success
    | ok row =>
      cases row with
      | none =>
        by_cases positive : 0 < quantity
        · simp [spend, spendWithoutAuthorization, allowed, found, positive, Bind.bind, Except.bind, throw] at success
        · simp [spend, spendWithoutAuthorization, allowed, found, positive, Bind.bind, Except.bind,
            Pure.pure, Except.pure] at success
          subst next
          rfl
      | some balance =>
        by_cases insufficient : balance.amount < quantity
        · simp [spend, spendWithoutAuthorization, allowed, found, insufficient, Bind.bind, Except.bind,
            throw] at success
        · by_cases fits : Fits (balance.amount - quantity)
          · simp [spend, spendWithoutAuthorization, allowed, found, insufficient, fits, Bind.bind, Except.bind] at success
            exact (write_effect ctx time store next owner _ success).2 slot outside
          · simp [spend, spendWithoutAuthorization, allowed, found, insufficient, fits, Bind.bind, Except.bind,
              throw] at success


/-- A successful balance credit only changes the recipient's SAC balance slot. -/
theorem receive_preserves_other_slot (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : FrameStore) (owner : Auth.ContractId) (quantity : Int)
    (authRequired clawbackEnabled : IssuerFlag)
    (success : receive ctx time store owner quantity authRequired clawbackEnabled = .ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal) (outside : slot ≠ ctx.slot .persistent (key owner)) :
    next slot = store slot := by
  cases allowed : requireAuthorized ctx store owner authRequired with
  | error error => simp [receive, allowed, Bind.bind, Except.bind] at success
  | ok approved =>
    cases found : read ctx store owner with
    | error error => simp [receive, allowed, found, Bind.bind, Except.bind] at success
    | ok row =>
      cases row with
      | some balance =>
        by_cases fits : Fits (balance.amount + quantity)
        · simp [receive, allowed, found, fits, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
          exact (write_effect ctx time store next owner _ success).2 slot outside
        · simp [receive, allowed, found, fits, Bind.bind, Except.bind, Pure.pure, Except.pure, throw] at success
      | none =>
        cases flag : clawbackEnabled () with
        | error error => simp [receive, allowed, found, flag, Bind.bind, Except.bind, Except.map] at success
        | ok inherited =>
          by_cases fits : Fits quantity
          · simp [receive, allowed, found, flag, fits, Bind.bind, Except.bind, Except.map] at success
            exact (write_effect ctx time store next owner _ success).2 slot outside
          · simp [receive, allowed, found, flag, fits, Bind.bind, Except.bind, Except.map, throw] at success


theorem spend_existing_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : FrameStore) (owner : Auth.ContractId) (amount : Int)
    (authRequired : IssuerFlag) (value : BalanceValue)
    (found : read ctx store owner = .ok (some value))
    (success : spend ctx time store owner amount authRequired = .ok next) :
    let slot := ctx.slot .persistent (key owner)
    value.authorized = true ∧ amount ≤ value.amount ∧ Fits (value.amount - amount) ∧
      Storage.valueAt next slot = some ⟨encode { value with amount := value.amount - amount }, none⟩ ∧
      ∀ other, other ≠ slot → next other = store other := by
  simp only [spend, requireAuthorized, authorized_present _ _ _ _ _ found,
    Bind.bind, Except.bind] at success
  by_cases flag : value.authorized = true
  · simp [flag, Pure.pure, Except.pure] at success
    simp only [spendWithoutAuthorization, found, Bind.bind, Except.bind] at success
    by_cases funded : value.amount < amount
    · simp [funded, throw, throwThe, MonadExceptOf.throw] at success
    · simp [funded] at success
      by_cases fits : Fits (value.amount - amount)
      · simp [fits] at success
        exact ⟨flag, Int.le_of_not_gt funded, fits, write_effect _ _ _ _ _ _ success⟩
      · simp [fits, throw, throwThe, MonadExceptOf.throw] at success
  · simp [flag, throw, throwThe, MonadExceptOf.throw] at success

theorem receive_existing_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : FrameStore) (owner : Auth.ContractId) (amount : Int)
    (authRequired clawbackEnabled : IssuerFlag) (value : BalanceValue)
    (found : read ctx store owner = .ok (some value))
    (success : receive ctx time store owner amount authRequired clawbackEnabled = .ok next) :
    let slot := ctx.slot .persistent (key owner)
    value.authorized = true ∧ Fits (value.amount + amount) ∧
      Storage.valueAt next slot = some ⟨encode { value with amount := value.amount + amount }, none⟩ ∧
      ∀ other, other ≠ slot → next other = store other := by
  simp only [receive, requireAuthorized, authorized_present _ _ _ _ _ found,
    found, Bind.bind, Except.bind] at success
  by_cases flag : value.authorized = true
  · simp [flag, Pure.pure, Except.pure] at success
    by_cases fits : Fits (value.amount + amount)
    · simp [fits] at success
      refine ⟨flag, fits, write_effect ctx time store next owner _ ?_⟩
      simpa only [flag] using success
    · simp [fits, throw, throwThe, MonadExceptOf.throw] at success
  · simp [flag, throw, throwThe, MonadExceptOf.throw] at success

theorem receive_missing_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : FrameStore) (owner : Auth.ContractId) (amount : Int)
    (authRequired clawbackEnabled : IssuerFlag) (flag : Bool)
    (missing : read ctx store owner = .ok none) (allowed : authRequired () = .ok false)
    (issuer : clawbackEnabled () = .ok flag)
    (success : receive ctx time store owner amount authRequired clawbackEnabled = .ok next) :
    let slot := ctx.slot .persistent (key owner)
    Fits amount ∧ Storage.valueAt next slot = some ⟨encode ⟨amount, true, flag⟩, none⟩ ∧
      ∀ other, other ≠ slot → next other = store other := by
  have authorizedOk : authorized ctx store owner authRequired = .ok true := by
    rw [authorized_missing _ _ _ _ missing, allowed]
    rfl
  simp [receive, requireAuthorized, authorizedOk, missing, issuer, Bind.bind, Except.bind,
    Pure.pure, Except.pure, Except.map] at success
  by_cases fits : Fits amount
  · simp [fits] at success
    exact ⟨fits, write_effect _ _ _ _ _ _ success⟩
  · simp [fits, throw, throwThe, MonadExceptOf.throw] at success

theorem set_authorized_existing_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : FrameStore) (owner : Auth.ContractId) (allow : Bool)
    (clawbackEnabled : IssuerFlag) (value : BalanceValue)
    (found : read ctx store owner = .ok (some value))
    (success : setAuthorized ctx time store owner allow clawbackEnabled = .ok next) :
    let slot := ctx.slot .persistent (key owner)
    Storage.valueAt next slot = some ⟨encode { value with authorized := allow }, none⟩ ∧
      ∀ other, other ≠ slot → next other = store other := by
  apply write_effect
  simpa [setAuthorized, found, Bind.bind, Except.bind, Pure.pure, Except.pure] using success

theorem set_authorized_missing_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : FrameStore) (owner : Auth.ContractId) (allow flag : Bool)
    (clawbackEnabled : IssuerFlag) (missing : read ctx store owner = .ok none)
    (issuer : clawbackEnabled () = .ok flag)
    (success : setAuthorized ctx time store owner allow clawbackEnabled = .ok next) :
    let slot := ctx.slot .persistent (key owner)
    Storage.valueAt next slot = some ⟨encode ⟨0, allow, flag⟩, none⟩ ∧
      ∀ other, other ≠ slot → next other = store other := by
  apply write_effect
  simpa [setAuthorized, missing, issuer, Bind.bind, Except.bind, Except.map] using success

theorem check_clawbackable_missing (ctx : StorageContext) (store : FrameStore)
    (owner : Auth.ContractId) (missing : read ctx store owner = .ok none) :
    checkClawbackable ctx store owner = .error (.hostError 0 10) := by
  simp [checkClawbackable, missing, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem check_clawbackable_existing (ctx : StorageContext) (store : FrameStore)
    (owner : Auth.ContractId) (value : BalanceValue) (found : read ctx store owner = .ok (some value)) :
    checkClawbackable ctx store owner =
      if value.clawback then .ok () else .error (.hostError 0 10) := by
  cases flag : value.clawback <;>
    simp [checkClawbackable, found, flag, Bind.bind, Except.bind,
      Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

end SorobanLean.Host.SacContractBalance
