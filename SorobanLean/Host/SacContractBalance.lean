import SorobanLean.Host.LedgerState

namespace SorobanLean.Host.SacContractBalance

open LedgerState (Store StorageContext)

abbrev IssuerFlag := Unit → Except HostError Bool

def balanceThreshold : UInt32 := 29 * 17280
def balanceExtension : UInt32 := 30 * 17280

def key (owner : Auth.ContractId) : RuntimeVal :=
  .vector [.symbol "Balance".toUTF8, .contractAddress owner]

theorem key_injective {first second : Auth.ContractId} (same : key first = key second) : first = second := by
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

def checkField (name : String) : RuntimeVal → Except HostError Unit
  | .symbol bytes =>
    if bytes = name.toUTF8 then .ok () else .error (.hostError 4 2)
  | _ => .error HostError.unexpectedType

def decodeSigned128 : RuntimeVal → Except HostError Int
  | .int128 .signed raw => .ok raw.toInt
  | _ => .error HostError.unexpectedType

def decode (value : RuntimeVal) : Except HostError BalanceValue := do
  let .map fields := value | throw HostError.unexpectedType
  let [(a, amount), (b, authorized), (c, clawback)] := fields | throw (.hostError 4 9)
  checkField "amount" a
  checkField "authorized" b
  checkField "clawback" c
  let amount ← decodeSigned128 amount
  let .bool authorized := authorized | throw HostError.unexpectedType
  let .bool clawback := clawback | throw HostError.unexpectedType
  return ⟨amount, authorized, clawback⟩

@[simp] theorem decode_encode (value : BalanceValue) (fits : Fits value.amount) :
    decode (encode value) = .ok value := by
  have amount : (BitVec.ofInt 128 value.amount).toInt = value.amount :=
    BitVec.toInt_ofInt_eq_self (by decide) fits.1 fits.2
  cases value
  simp_all [encode, decode, checkField, decodeSigned128, Bind.bind, Except.bind, Pure.pure, Except.pure]

abbrev successfulBind {act : Except ε α} {next : α → Except ε β} {value : β} :=
  @Host.successfulBind _ _ _ act next value
abbrev mapError_eq_ok {f : ε₁ → ε₂} {act : Except ε₁ α} {value : α} :=
  @Host.mapError_eq_ok _ _ _ f act value
abbrev map_eq_ok {f : α → β} {act : Except ε α} {value : β} :=
  @Host.map_eq_ok _ _ _ f act value

theorem decode_fits {raw : RuntimeVal} {value : BalanceValue} (h : decode raw = .ok value) :
    Fits value.amount := by
  unfold decode at h
  cases raw with
  | map fields =>
    rcases fields with _ | ⟨⟨a, amt⟩, _ | ⟨⟨b, auth⟩, _ | ⟨⟨c, claw⟩, _ | _⟩⟩⟩ <;> try (simp at h; done)
    obtain ⟨_, _, h⟩ := successfulBind h; obtain ⟨_, _, h⟩ := successfulBind h
    obtain ⟨_, _, h⟩ := successfulBind h; obtain ⟨amtVal, hAmt, h⟩ := successfulBind h
    cases amt with
    | int128 sign bits =>
      cases sign <;> simp [decodeSigned128] at hAmt; subst amtVal
      cases auth <;> cases claw <;> simp [Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
      cases h; exact ⟨BitVec.le_toInt _, BitVec.toInt_lt⟩
    | _ => simp [decodeSigned128] at hAmt
  | _ => simp at h

def readLedgerSlot (ctx : StorageContext) (store : Store) (durability : Storage.Durability)
    (key : RuntimeVal) : Except HostError (Option RuntimeVal) := do
  let slot := ctx.slot durability key
  (Storage.enforce ctx slot .readOnly).mapError HostError.ofStorageError
  return Storage.valueAt store slot

theorem readLedgerSlot_outside_footprint (ctx : StorageContext) (store : Store)
    (durability : Storage.Durability) (key : RuntimeVal)
    (nonInstance : durability ≠ .instance)
    (outside : ctx.footprint (ctx.slot durability key) = none) :
    readLedgerSlot ctx store durability key = .error (.hostError 3 5) := by
  have denied := Storage.enforce_ledger_outside_footprint ctx
    (ctx.slot durability key) .readOnly (by simpa [Storage.Context.slot] using nonInstance) outside
  simp [readLedgerSlot, denied, HostError.ofStorageError, Bind.bind, Except.bind, Except.mapError]

/-- The model sees entries after footprint formation and ledger restoration. -/
def readRaw (ctx : StorageContext) (store : Store) (owner : Auth.ContractId) :
    Except HostError (Option RuntimeVal) :=
  readLedgerSlot ctx store .persistent (key owner)

def read (ctx : StorageContext) (store : Store) (owner : Auth.ContractId) :
    Except HostError (Option BalanceValue) := do
  (← readRaw ctx store owner).mapM decode

def extend (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner : Auth.ContractId) : Except HostError Store :=
  (Storage.extendContractDataTtl ctx store time .persistent (key owner)
    balanceThreshold balanceExtension).mapError HostError.ofStorageError

def balance (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner : Auth.ContractId) : Except HostError (Int × Store) := do
  match ← readRaw ctx store owner with
  | none => return (0, store)
  | some raw =>
    let next ← extend ctx time store owner
    let value ← decode raw
    return (value.amount, next)

def authorized (ctx : StorageContext) (store : Store) (owner : Auth.ContractId)
    (authRequired : IssuerFlag) : Except HostError Bool := do
  match ← read ctx store owner with
  | none => return !(← authRequired ())
  | some value => return value.authorized

private def write (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner : Auth.ContractId) (value : BalanceValue) : Except HostError Store := do
  let updated ← (Storage.putContractData ctx store .persistent (key owner)
    (encode value)).mapError HostError.ofStorageError
  extend ctx time updated owner

/-- A new entry starts at zero and inherits the issuer's clawback flag. -/
def setAuthorized (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner : Auth.ContractId) (allow : Bool) (clawbackEnabled : IssuerFlag) :
    Except HostError Store := do
  let value ← match ← read ctx store owner with
    | some existing => pure { existing with authorized := allow }
    | none => (clawbackEnabled ()).map fun flag => (⟨0, allow, flag⟩ : BalanceValue)
  write ctx time store owner value

def checkClawbackable (ctx : StorageContext) (store : Store) (owner : Auth.ContractId) :
    Except HostError Unit := do
  let some value ← read ctx store owner | throw (.hostError 0 10)
  unless value.clawback do throw (.hostError 0 10)

private def requireAuthorized (ctx : StorageContext) (store : Store) (owner : Auth.ContractId)
    (authRequired : IssuerFlag) : Except HostError Unit := do
  unless ← authorized ctx store owner authRequired do throw (.hostError 0 11)

def spendWithoutAuthorization (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner : Auth.ContractId) (amount : Int) : Except HostError Store := do
  match ← read ctx store owner with
  | none =>
    if amount > 0 then throw (.hostError 0 10)
    else return store
  | some value =>
    if value.amount < amount then throw (.hostError 0 10)
    let updated := value.amount - amount
    if Fits updated then write ctx time store owner { value with amount := updated }
    else throw (.hostError 0 12)

def spend (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner : Auth.ContractId) (amount : Int) (authRequired : IssuerFlag) :
    Except HostError Store := do
  requireAuthorized ctx store owner authRequired
  spendWithoutAuthorization ctx time store owner amount

def receive (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner : Auth.ContractId) (amount : Int) (authRequired clawbackEnabled : IssuerFlag) :
    Except HostError Store := do
  requireAuthorized ctx store owner authRequired
  let value ← match ← read ctx store owner with
    | none => (clawbackEnabled ()).map fun flag => (⟨0, true, flag⟩ : BalanceValue)
    | some value => pure value
  let updated := value.amount + amount
  if Fits updated then write ctx time store owner { value with amount := updated }
  else throw (.hostError 0 12)

theorem balance_missing (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner : Auth.ContractId) (missing : readRaw ctx store owner = .ok none) :
    balance ctx time store owner = .ok (0, store) := by
  simp [balance, missing, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem balance_present (ctx : StorageContext) (time : Storage.LedgerTime) (store next : Store)
    (owner : Auth.ContractId) (raw : RuntimeVal) (value : BalanceValue)
    (found : readRaw ctx store owner = .ok (some raw)) (decoded : decode raw = .ok value)
    (extended : extend ctx time store owner = .ok next) :
    balance ctx time store owner = .ok (value.amount, next) := by
  simp [balance, found, decoded, extended, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem read_outside_footprint (ctx : StorageContext) (store : Store) (owner : Auth.ContractId)
    (outside : ctx.footprint (ctx.slot .persistent (key owner)) = none) :
    readRaw ctx store owner = .error (.hostError 3 5) :=
  readLedgerSlot_outside_footprint ctx store .persistent (key owner) (by decide) outside

theorem authorized_missing (ctx : StorageContext) (store : Store) (owner : Auth.ContractId)
    (authRequired : IssuerFlag) (missing : read ctx store owner = .ok none) :
    authorized ctx store owner authRequired = (authRequired ()).map (!·) := by
  cases issuer : authRequired () <;>
    simp [authorized, missing, issuer, Bind.bind, Except.bind, Except.map, Pure.pure, Except.pure]

theorem authorized_present (ctx : StorageContext) (store : Store) (owner : Auth.ContractId)
    (authRequired : IssuerFlag) (value : BalanceValue) (found : read ctx store owner = .ok (some value)) :
    authorized ctx store owner authRequired = .ok value.authorized := by
  simp [authorized, found, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem spend_deauthorized (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner : Auth.ContractId) (amount : Int) (authRequired : IssuerFlag)
    (denied : authorized ctx store owner authRequired = .ok false) :
    spend ctx time store owner amount authRequired = .error (.hostError 0 11) := by
  simp [spend, requireAuthorized, denied, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem receive_deauthorized (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner : Auth.ContractId) (amount : Int) (authRequired clawbackEnabled : IssuerFlag)
    (denied : authorized ctx store owner authRequired = .ok false) :
    receive ctx time store owner amount authRequired clawbackEnabled = .error (.hostError 0 11) := by
  simp [receive, requireAuthorized, denied, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem spend_missing (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner : Auth.ContractId) (amount : Int) (missing : read ctx store owner = .ok none) :
    spendWithoutAuthorization ctx time store owner amount =
      if amount > 0 then .error (.hostError 0 10) else .ok store := by
  by_cases positive : amount > 0 <;>
    simp [spendWithoutAuthorization, missing, positive, Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

private theorem extend_result (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : Store) (owner : Auth.ContractId) (success : extend ctx time store owner = .ok next) :
    Storage.extendContractDataTtl ctx store time .persistent (key owner) balanceThreshold balanceExtension = .ok next :=
  mapError_eq_ok success

theorem extend_effect (ctx : StorageContext) (time : Storage.LedgerTime) (store next : Store)
    (owner : Auth.ContractId) (success : extend ctx time store owner = .ok next) :
    let slot := ctx.slot .persistent (key owner)
    Storage.valueAt next slot = Storage.valueAt store slot ∧
      ∃ old final, Storage.ttlAt store slot = some old ∧ Storage.ttlAt next slot = some final ∧
        old.toNat ≤ final.toNat := by
  have extended := extend_result ctx time store next owner success
  rw [Storage.extend_contract_data_ttl_spec] at extended
  have ordered : ¬ balanceExtension.toNat < balanceThreshold.toNat := by decide
  simp only [reduceCtorEq, ↓reduceIte, ordered] at extended
  obtain ⟨entry, prepared, extended⟩ := map_eq_ok extended
  have oldEntry := Storage.prepare_ttl_entry _ _ _ _ _ _ prepared
  split at extended <;> subst next
  · let deadline := UInt32.ofNat (min (time.sequence.toNat + balanceExtension.toNat) time.maxLiveUntil.toNat)
    let final := if entry.liveUntil.toNat < deadline.toNat then deadline else entry.liveUntil
    refine ⟨by simp [Storage.valueAt, Storage.apply_ttl_at_slot _ _ _ _ oldEntry, oldEntry],
      entry.liveUntil, final, by simp [Storage.ttlAt, oldEntry],
      by simp [Storage.ttlAt, Storage.apply_ttl_at_slot _ _ _ _ oldEntry, final, deadline], ?_⟩
    unfold final; split <;> omega
  · refine ⟨rfl, entry.liveUntil, entry.liveUntil, by simp [Storage.ttlAt, oldEntry],
      by simp [Storage.ttlAt, oldEntry], Nat.le_refl _⟩

private theorem write_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : Store) (owner : Auth.ContractId) (value : BalanceValue)
    (success : write ctx time store owner value = .ok next) :
    let slot := ctx.slot .persistent (key owner)
    Storage.valueAt next slot = some (encode value) ∧ ∀ other, other ≠ slot → next other = store other := by
  obtain ⟨written, putErr, extOk⟩ := successfulBind success
  obtain ⟨updated, _, unchanged⟩ := Storage.put_contract_data_effect _ _ _ _ _ _ (mapError_eq_ok putErr)
  obtain ⟨dataPreserved, _⟩ := extend_effect ctx time written next owner extOk
  exact ⟨dataPreserved.trans updated, fun other notBalance =>
    (Storage.extend_contract_data_ttl_other_slot _ _ _ _ _ _ _ _ (extend_result _ _ _ _ _ extOk) _ notBalance).trans
      (unchanged other notBalance)⟩

theorem write_read_and_balance (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : Store) (owner : Auth.ContractId) (value : BalanceValue)
    (fits : Fits value.amount) (success : write ctx time store owner value = .ok next) :
    read ctx next owner = .ok (some value) ∧ ∃ post, balance ctx time next owner = .ok (value.amount, post) := by
  obtain ⟨written, putErr, extOk⟩ := successfulBind success
  have put := mapError_eq_ok putErr
  have hRead := Storage.enforce_read_of_write _ _ (Storage.write_access_of_put_contract_data_ok _ _ _ _ _ _ put)
  have hExtSpec := extend_result _ _ _ _ _ extOk
  rw [Storage.extend_contract_data_ttl_spec] at hExtSpec
  have hOrd : ¬ balanceExtension.toNat < balanceThreshold.toNat := by decide
  simp only [reduceCtorEq, ↓reduceIte, hOrd] at hExtSpec
  obtain ⟨entry, hPrep, _⟩ := map_eq_ok hExtSpec
  have hLive := (Storage.prepare_ttl_requires_live _ _ _ _ _ _ hPrep).2
  have hOld := Storage.prepare_ttl_entry _ _ _ _ _ _ hPrep
  obtain ⟨hVal, oldTtl, final, hOldTtl, hNewTtl, hLe⟩ := extend_effect _ _ _ _ _ extOk
  have hTtlEq : oldTtl = entry.liveUntil := by simp [Storage.ttlAt, hOld] at hOldTtl; exact hOldTtl.symm
  have hNotLt : ¬ final.toNat < time.sequence.toNat := Nat.not_lt.mpr (Nat.le_trans hLive (hTtlEq ▸ hLe))
  have hNextVal : Storage.valueAt next (ctx.slot .persistent (key owner)) = some (encode value) :=
    hVal.trans (Storage.put_contract_data_effect _ _ _ _ _ _ put).1
  have hReadRaw : readRaw ctx next owner = .ok (some (encode value)) := by
    simp [readRaw, readLedgerSlot, hRead, hNextVal, Bind.bind, Except.bind, Except.mapError, Pure.pure, Except.pure]
  refine ⟨by simp [read, hReadRaw, decode_encode value fits, Bind.bind, Except.bind, Option.mapM, Functor.map, Except.map], ?_⟩
  cases hs : next (ctx.slot .persistent (key owner)) with
  | none => simp [Storage.ttlAt, hs] at hNewTtl
  | some e =>
    rcases e with ⟨ev, eTtl⟩; simp only [Storage.ttlAt, hs, Option.bind_some] at hNewTtl; subst eTtl
    have hPrepNext : Storage.prepareTtl ctx next time (ctx.slot .persistent (key owner)) balanceExtension = .ok ⟨ev, final⟩ := by
      simp [Storage.prepareTtl, hRead, hs]; simp [Storage.Context.slot, hNotLt]
    exact ⟨_, by
      simp only [balance, hReadRaw, decode_encode value fits, Bind.bind, Except.bind, Pure.pure, Except.pure]
      unfold extend; rw [Storage.extend_contract_data_ttl_spec]; simp [hOrd, hPrepNext, Except.map, Except.mapError]; rfl⟩

/-- A successful balance debit only changes the owner's SAC balance slot. -/
theorem spend_preserves_other_slot (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : Store) (owner : Auth.ContractId) (quantity : Int) (authRequired : IssuerFlag)
    (success : spend ctx time store owner quantity authRequired = .ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal) (outside : slot ≠ ctx.slot .persistent (key owner)) :
    next slot = store slot := by
  obtain ⟨_, _, success⟩ := successfulBind success
  obtain ⟨_ | balance, _, success⟩ := successfulBind success
  · by_cases hPos : quantity > 0 <;> simp [hPos, throw, throwThe, MonadExceptOf.throw, Pure.pure, Except.pure] at success
    cases success; rfl
  · by_cases hLt : balance.amount < quantity
    · simp [hLt, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at success
    · by_cases hFits : Fits (balance.amount - quantity)
      · simp only [hLt, hFits, ↓reduceIte] at success
        exact (write_effect ctx time store next owner _ success).2 slot outside
      · simp [hLt, hFits, throw, throwThe, MonadExceptOf.throw] at success

/-- A successful balance credit only changes the recipient's SAC balance slot. -/
theorem receive_preserves_other_slot (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : Store) (owner : Auth.ContractId) (quantity : Int)
    (authRequired clawbackEnabled : IssuerFlag)
    (success : receive ctx time store owner quantity authRequired clawbackEnabled = .ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal) (outside : slot ≠ ctx.slot .persistent (key owner)) :
    next slot = store slot := by
  obtain ⟨_, _, success⟩ := successfulBind success
  obtain ⟨_, _, success⟩ := successfulBind success; dsimp only at success
  split at success <;> · obtain ⟨_, _, success⟩ := successfulBind success; split at success; exact (write_effect ctx time store next owner _ success).2 slot outside; contradiction

theorem spend_existing_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : Store) (owner : Auth.ContractId) (amount : Int)
    (authRequired : IssuerFlag) (value : BalanceValue)
    (found : read ctx store owner = .ok (some value))
    (success : spend ctx time store owner amount authRequired = .ok next) :
    let slot := ctx.slot .persistent (key owner)
    value.authorized = true ∧ amount ≤ value.amount ∧ Fits (value.amount - amount) ∧
      Storage.valueAt next slot = some (encode { value with amount := value.amount - amount }) ∧
      ∀ other, other ≠ slot → next other = store other := by
  cases hAuth : value.authorized
  · simp [spend, requireAuthorized, authorized_present _ _ _ _ _ found, hAuth,
      Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at success
  · simp only [spend, requireAuthorized, authorized_present _ _ _ _ _ found, hAuth,
      spendWithoutAuthorization, found, Bind.bind, Except.bind, Pure.pure, Except.pure, ↓reduceIte] at success
    split at success <;> try contradiction
    rename_i funded; split at success <;> try contradiction
    exact ⟨rfl, Int.le_of_not_gt funded, ‹_›, write_effect _ _ _ _ _ _ success⟩

theorem receive_existing_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : Store) (owner : Auth.ContractId) (amount : Int)
    (authRequired clawbackEnabled : IssuerFlag) (value : BalanceValue)
    (found : read ctx store owner = .ok (some value))
    (success : receive ctx time store owner amount authRequired clawbackEnabled = .ok next) :
    let slot := ctx.slot .persistent (key owner)
    value.authorized = true ∧ Fits (value.amount + amount) ∧
      Storage.valueAt next slot = some (encode { value with amount := value.amount + amount }) ∧
      ∀ other, other ≠ slot → next other = store other := by
  cases hAuth : value.authorized
  · simp [receive, requireAuthorized, authorized_present _ _ _ _ _ found, hAuth,
      Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at success
  · simp only [receive, requireAuthorized, authorized_present _ _ _ _ _ found, hAuth,
      found, Bind.bind, Except.bind, Pure.pure, Except.pure, ↓reduceIte] at success
    split at success <;> try contradiction
    exact ⟨rfl, ‹_›, write_effect _ _ _ _ _ _ success⟩

theorem receive_missing_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : Store) (owner : Auth.ContractId) (amount : Int)
    (authRequired clawbackEnabled : IssuerFlag) (flag : Bool)
    (missing : read ctx store owner = .ok none) (allowed : authRequired () = .ok false)
    (issuer : clawbackEnabled () = .ok flag)
    (success : receive ctx time store owner amount authRequired clawbackEnabled = .ok next) :
    let slot := ctx.slot .persistent (key owner)
    Fits amount ∧ Storage.valueAt next slot = some (encode ⟨amount, true, flag⟩) ∧
      ∀ other, other ≠ slot → next other = store other := by
  have authorizedOk : authorized ctx store owner authRequired = .ok true := by
    rw [authorized_missing _ _ _ _ missing, allowed]; rfl
  simp [receive, requireAuthorized, authorizedOk, missing, issuer, Bind.bind, Except.bind,
    Pure.pure, Except.pure, Except.map] at success
  split at success; exact ⟨‹_›, write_effect _ _ _ _ _ _ success⟩; contradiction

theorem set_authorized_existing_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : Store) (owner : Auth.ContractId) (allow : Bool)
    (clawbackEnabled : IssuerFlag) (value : BalanceValue)
    (found : read ctx store owner = .ok (some value))
    (success : setAuthorized ctx time store owner allow clawbackEnabled = .ok next) :
    let slot := ctx.slot .persistent (key owner)
    Storage.valueAt next slot = some (encode { value with authorized := allow }) ∧
      ∀ other, other ≠ slot → next other = store other := by
  apply write_effect; simpa [setAuthorized, found, Bind.bind, Except.bind, Pure.pure, Except.pure] using success

theorem set_authorized_missing_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : Store) (owner : Auth.ContractId) (allow flag : Bool)
    (clawbackEnabled : IssuerFlag) (missing : read ctx store owner = .ok none)
    (issuer : clawbackEnabled () = .ok flag)
    (success : setAuthorized ctx time store owner allow clawbackEnabled = .ok next) :
    let slot := ctx.slot .persistent (key owner)
    Storage.valueAt next slot = some (encode ⟨0, allow, flag⟩) ∧
      ∀ other, other ≠ slot → next other = store other := by
  apply write_effect; simpa [setAuthorized, missing, issuer, Bind.bind, Except.bind, Except.map] using success

theorem check_clawbackable_missing (ctx : StorageContext) (store : Store)
    (owner : Auth.ContractId) (missing : read ctx store owner = .ok none) :
    checkClawbackable ctx store owner = .error (.hostError 0 10) := by
  simp [checkClawbackable, missing, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem check_clawbackable_existing (ctx : StorageContext) (store : Store)
    (owner : Auth.ContractId) (value : BalanceValue) (found : read ctx store owner = .ok (some value)) :
    checkClawbackable ctx store owner = if value.clawback then .ok () else .error (.hostError 0 10) := by
  cases flag : value.clawback <;>
    simp [checkClawbackable, found, flag, Bind.bind, Except.bind, Pure.pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem read_congr_slot {ctx : StorageContext} {s₁ s₂ : Store} {owner : Auth.ContractId}
    (same : s₂ (ctx.slot .persistent (key owner)) = s₁ (ctx.slot .persistent (key owner))) :
    read ctx s₂ owner = read ctx s₁ owner := by
  simp only [read, readRaw, readLedgerSlot, Storage.valueAt, same]

theorem read_of_valueAt_encode {ctx : StorageContext} {s₁ s₂ : Store} {owner : Auth.ContractId}
    {oldOpt : Option BalanceValue} {newVal : BalanceValue}
    (oldRead : read ctx s₁ owner = .ok oldOpt)
    (valEq : Storage.valueAt s₂ (ctx.slot .persistent (key owner)) = some (encode newVal))
    (fits : Fits newVal.amount) :
    read ctx s₂ owner = .ok (some newVal) := by
  unfold read readRaw readLedgerSlot at oldRead ⊢
  obtain ⟨_, hRaw, _⟩ := successfulBind oldRead
  obtain ⟨⟨⟩, hEnf, _⟩ := successfulBind hRaw
  simp [hEnf, valEq, decode_encode newVal fits,
    Bind.bind, Except.bind, Pure.pure, Except.pure, Option.mapM, Functor.map, Except.map]

theorem read_eq_ok_valueAt {ctx : StorageContext} {store : Store} {owner : Auth.ContractId}
    {opt : Option BalanceValue} (h : read ctx store owner = .ok opt) :
    match opt with
    | none => Storage.valueAt store (ctx.slot .persistent (key owner)) = none
    | some v => ∃ raw, Storage.valueAt store (ctx.slot .persistent (key owner)) = some raw ∧ decode raw = .ok v := by
  unfold read readRaw readLedgerSlot at h
  obtain ⟨rawOpt, hRaw, hDec⟩ := successfulBind h
  obtain ⟨_, _, hPure⟩ := successfulBind hRaw
  cases hPure
  cases hVal : Storage.valueAt store (ctx.slot .persistent (key owner)) with
  | none => rw [hVal] at hDec; simp [Option.mapM, Pure.pure, Except.pure] at hDec; subst opt; rfl
  | some raw =>
    rw [hVal] at hDec; simp only [Option.mapM, Functor.map, Except.map] at hDec
    cases hD : decode raw with
    | error => simp [hD] at hDec
    | ok val => simp [hD] at hDec; subst opt; exact ⟨raw, rfl, hD⟩

theorem receive_missing_exists {ctx : StorageContext} {time : Storage.LedgerTime}
    {store next : Store} {owner : Auth.ContractId} {amount : Int}
    {authRequired clawbackEnabled : IssuerFlag}
    (missing : read ctx store owner = .ok none) (allowed : authRequired () = .ok false)
    (success : receive ctx time store owner amount authRequired clawbackEnabled = .ok next) :
    ∃ flag : Bool, Fits amount ∧
      Storage.valueAt next (ctx.slot .persistent (key owner)) = some (encode ⟨amount, true, flag⟩) ∧
      ∀ other, other ≠ ctx.slot .persistent (key owner) → next other = store other := by
  have hOrig := success
  unfold receive at success
  obtain ⟨_, _, success⟩ := successfulBind success
  obtain ⟨opt, hOpt, success⟩ := successfulBind success
  rw [missing, Except.ok.injEq] at hOpt; subst hOpt
  obtain ⟨_, hVal, _⟩ := successfulBind success
  obtain ⟨flag, hClaw, _⟩ := map_eq_ok hVal
  exact ⟨flag, receive_missing_effect ctx time store next owner amount authRequired clawbackEnabled flag
    missing allowed hClaw hOrig⟩

theorem spend_bal_effect {ctx : StorageContext} {time : Storage.LedgerTime}
    {store next : Store} {owner : Auth.ContractId} {amount : Int}
    {authRequired : IssuerFlag} (nonneg : 0 ≤ amount)
    (success : spend ctx time store owner amount authRequired = .ok next) :
    ∃ prevOpt postOpt,
      read ctx store owner = .ok prevOpt ∧
      read ctx next owner = .ok postOpt ∧
      amount ≤ prevOpt.elim 0 (·.amount) ∧
      postOpt.elim 0 (·.amount) = prevOpt.elim 0 (·.amount) - amount ∧
      ∀ other, other ≠ ctx.slot .persistent (key owner) → next other = store other := by
  unfold spend spendWithoutAuthorization at success
  obtain ⟨_, _, success⟩ := successfulBind success
  obtain ⟨prevOpt, hRead, success⟩ := successfulBind success
  cases prevOpt with
  | none =>
    by_cases hPos : amount > 0
    · simp [hPos, throw, throwThe, MonadExceptOf.throw] at success
    · simp only [hPos, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at success
      subst next
      exact ⟨none, none, hRead, hRead, by simp; omega, by simp; omega, fun _ _ => rfl⟩
  | some val =>
    by_cases hLt : val.amount < amount
    · simp [hLt, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at success
    · by_cases hFits : Fits (val.amount - amount)
      · simp only [hLt, hFits, ↓reduceIte] at success
        have hPost := (write_read_and_balance ctx time store next owner
          { val with amount := val.amount - amount } hFits success).1
        exact ⟨some val, some { val with amount := val.amount - amount }, hRead, hPost,
          Int.le_of_not_gt hLt, rfl, (write_effect _ _ _ _ _ _ success).2⟩
      · simp [hLt, hFits, throw, throwThe, MonadExceptOf.throw] at success

theorem receive_bal_effect {ctx : StorageContext} {time : Storage.LedgerTime}
    {store next : Store} {owner : Auth.ContractId} {amount : Int}
    {authRequired clawbackEnabled : IssuerFlag}
    (success : receive ctx time store owner amount authRequired clawbackEnabled = .ok next) :
    ∃ prevOpt postVal,
      read ctx store owner = .ok prevOpt ∧
      read ctx next owner = .ok (some postVal) ∧
      (∃ post, balance ctx time next owner = .ok (postVal.amount, post)) ∧
      postVal.amount = prevOpt.elim 0 (·.amount) + amount ∧
      ∀ other, other ≠ ctx.slot .persistent (key owner) → next other = store other := by
  unfold receive at success
  obtain ⟨_, _, success⟩ := successfulBind success
  obtain ⟨prevOpt, hRead, success⟩ := successfulBind success
  cases prevOpt with
  | none =>
    obtain ⟨_, hMap, success⟩ := successfulBind success
    obtain ⟨flag, _, rfl⟩ := map_eq_ok hMap
    simp only [Int.zero_add] at success
    by_cases hFits : Fits amount
    · simp only [hFits, ↓reduceIte] at success
      have ⟨hPost, hBal⟩ := write_read_and_balance ctx time store next owner ⟨amount, true, flag⟩ hFits success
      exact ⟨none, ⟨amount, true, flag⟩, hRead, hPost, hBal, by simp, (write_effect _ _ _ _ _ _ success).2⟩
    · simp [hFits, throw, throwThe, MonadExceptOf.throw] at success
  | some val =>
    simp only [Pure.pure, Except.pure, Bind.bind, Except.bind] at success
    by_cases hFits : Fits (val.amount + amount)
    · simp only [hFits, ↓reduceIte] at success
      have ⟨hPost, hBal⟩ := write_read_and_balance ctx time store next owner
        { val with amount := val.amount + amount } hFits success
      exact ⟨some val, { val with amount := val.amount + amount }, hRead, hPost, hBal, rfl,
        (write_effect _ _ _ _ _ _ success).2⟩
    · simp [hFits, throw, throwThe, MonadExceptOf.throw] at success

end SorobanLean.Host.SacContractBalance
