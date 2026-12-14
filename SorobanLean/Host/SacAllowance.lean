import SorobanLean.Host.SacContractBalance

namespace SorobanLean.Host.SacAllowance

open LedgerState (Store StorageContext)
open SacContractBalance (Fits checkField decodeSigned128 readLedgerSlot
  readLedgerSlot_outside_footprint successfulBind mapError_eq_ok map_eq_ok)

def key (owner spender : RuntimeVal) : RuntimeVal :=
  .vector [.symbol "Allowance".toUTF8,
    .map [(.symbol "from".toUTF8, owner), (.symbol "spender".toUTF8, spender)]]

theorem key_injective {owner spender otherOwner otherSpender : RuntimeVal}
    (same : key owner spender = key otherOwner otherSpender) :
    owner = otherOwner ∧ spender = otherSpender := by
  simpa [key] using same

structure AllowanceValue where
  amount : Int
  liveUntil : UInt32
  deriving DecidableEq, Repr

def encode (value : AllowanceValue) : RuntimeVal :=
  .map [(.symbol "amount".toUTF8, .int128 .signed (BitVec.ofInt 128 value.amount)),
    (.symbol "live_until_ledger".toUTF8, .u32 value.liveUntil.toBitVec)]

def decode (value : RuntimeVal) : Except HostError AllowanceValue := do
  let .map fields := value | throw HostError.unexpectedType
  let [(a, amount), (b, deadline)] := fields | throw (.hostError 4 9)
  checkField "amount" a
  checkField "live_until_ledger" b
  let amount ← decodeSigned128 amount
  let .u32 deadline := deadline | throw HostError.unexpectedType
  return ⟨amount, UInt32.ofBitVec deadline⟩

@[simp] theorem decode_encode (value : AllowanceValue) (fits : Fits value.amount) :
    decode (encode value) = .ok value := by
  have amount : (BitVec.ofInt 128 value.amount).toInt = value.amount :=
    BitVec.toInt_ofInt_eq_self (by decide) fits.1 fits.2
  cases value
  simp_all [encode, decode, checkField, decodeSigned128, Bind.bind, Except.bind, Pure.pure, Except.pure]

def readEntry (ctx : StorageContext) (store : Store) (owner spender : RuntimeVal) :
    Except HostError (Option AllowanceValue) := do
  (← readLedgerSlot ctx store .temporary (key owner spender)).mapM decode

/-- An allowance's recorded deadline is inclusive. The host has already discarded
    expired temporary ledger entries before the model observes them. -/
def available (time : Storage.LedgerTime) : Option AllowanceValue → Int
  | none => 0
  | some value => if value.liveUntil < time.sequence then 0 else value.amount

def read (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner spender : RuntimeVal) : Except HostError Int :=
  (readEntry ctx store owner spender).map (available time)

private def extendPhysical (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner spender : RuntimeVal) (liveUntil : UInt32) : Except Storage.Error Store :=
  let duration := UInt32.ofNat (liveUntil.toNat - time.sequence.toNat)
  Storage.extendContractDataTtl ctx store time .temporary (key owner spender) duration duration

/-- Shortening the recorded deadline and clearing the amount both preserve the physical TTL. -/
def write (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner spender : RuntimeVal) (amount : Int) (liveUntil : UInt32) : Except HostError Store := do
  if time.maxLiveUntil < liveUntil ∨ (0 < amount ∧ liveUntil < time.sequence) then
    throw (.hostError 0 9)
  let existing ← readEntry ctx store owner spender
  if existing = none ∧ amount ≤ 0 then
    return store
  unless Fits amount do throw (.hostError 0 12)
  let value : AllowanceValue := ⟨amount, liveUntil⟩
  let written ← (Storage.putContractData ctx store .temporary (key owner spender)
    (encode value)).mapError HostError.ofStorageError
  let old := (existing.map (·.liveUntil)).getD 0
  if 0 < amount ∧ old < liveUntil then
    (extendPhysical ctx time written owner spender liveUntil).mapError HostError.ofStorageError
  else
    return written

def spend (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner spender : RuntimeVal) (amount : Int) : Except HostError Store := do
  let existing ← readEntry ctx store owner spender
  let allowed := available time existing
  if allowed < amount then throw (.hostError 0 9)
  if 0 < amount then
    let some value := existing | throw (HostError.ofStorageError .missingValue)
    let remaining := allowed - amount
    if Fits remaining then write ctx time store owner spender remaining value.liveUntil
    else throw (.hostError 0 12)
  else
    return store

theorem read_missing (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner spender : RuntimeVal) (missing : readEntry ctx store owner spender = .ok none) :
    read ctx time store owner spender = .ok 0 := by
  simp [read, missing, available, Except.map]

theorem read_expired (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner spender : RuntimeVal) (value : AllowanceValue)
    (present : readEntry ctx store owner spender = .ok (some value))
    (expired : value.liveUntil < time.sequence) :
    read ctx time store owner spender = .ok 0 := by
  simp [read, present, available, expired, Except.map]

theorem read_live (ctx : StorageContext) (time : Storage.LedgerTime) (store : Store)
    (owner spender : RuntimeVal) (value : AllowanceValue)
    (present : readEntry ctx store owner spender = .ok (some value))
    (live : time.sequence ≤ value.liveUntil) :
    read ctx time store owner spender = .ok value.amount := by
  simp [read, present, available, UInt32.not_lt.mpr live, Except.map]

theorem read_outside_footprint (ctx : StorageContext) (store : Store)
    (owner spender : RuntimeVal) (outside : ctx.footprint (ctx.slot .temporary (key owner spender)) = none) :
    readEntry ctx store owner spender = .error (.hostError 3 5) := by
  simp [readEntry, readLedgerSlot_outside_footprint ctx store .temporary (key owner spender)
    (by decide) outside, Bind.bind, Except.bind]

theorem write_bad_deadline (ctx : StorageContext) (time : Storage.LedgerTime)
    (store : Store) (owner spender : RuntimeVal) (amount : Int) (liveUntil : UInt32)
    (invalid : time.maxLiveUntil < liveUntil ∨ (0 < amount ∧ liveUntil < time.sequence)) :
    write ctx time store owner spender amount liveUntil = .error (.hostError 0 9) := by
  simp [write, invalid, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem write_zero_missing (ctx : StorageContext) (time : Storage.LedgerTime)
    (store : Store) (owner spender : RuntimeVal) (liveUntil : UInt32)
    (missing : readEntry ctx store owner spender = .ok none)
    (fits : liveUntil ≤ time.maxLiveUntil) :
    write ctx time store owner spender 0 liveUntil = .ok store := by
  simp [write, missing, UInt32.not_lt.mpr fits, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem spend_exceeds (ctx : StorageContext) (time : Storage.LedgerTime)
    (store : Store) (owner spender : RuntimeVal) (amount allowed : Int)
    (readOk : read ctx time store owner spender = .ok allowed) (insufficient : allowed < amount) :
    spend ctx time store owner spender amount = .error (.hostError 0 9) := by
  obtain ⟨_, found, hAvail⟩ := map_eq_ok readOk
  simp [spend, found, hAvail, insufficient, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem spend_zero (ctx : StorageContext) (time : Storage.LedgerTime)
    (store : Store) (owner spender : RuntimeVal) (allowed : Int)
    (readOk : read ctx time store owner spender = .ok allowed) (nonnegative : 0 ≤ allowed) :
    spend ctx time store owner spender 0 = .ok store := by
  obtain ⟨_, found, hAvail⟩ := map_eq_ok readOk
  simp [spend, found, hAvail, Int.not_lt.mpr nonnegative, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem extend_physical_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : Store) (owner spender : RuntimeVal) (liveUntil : UInt32)
    (live : time.sequence ≤ liveUntil) (bounded : liveUntil ≤ time.maxLiveUntil)
    (success : extendPhysical ctx time store owner spender liveUntil = .ok next) :
    let slot := ctx.slot .temporary (key owner spender)
    Storage.valueAt next slot = Storage.valueAt store slot ∧
      Storage.ttlAt next slot =
        (Storage.ttlAt store slot).map (fun old => if old < liveUntil then liveUntil else old) ∧
      ∀ other, other ≠ slot → next other = store other := by
  let slot := ctx.slot .temporary (key owner spender)
  let duration := UInt32.ofNat (liveUntil.toNat - time.sequence.toNat)
  change Storage.extendContractDataTtl ctx store time .temporary (key owner spender) duration duration = .ok next at success
  have others := Storage.extend_contract_data_ttl_other_slot _ _ _ _ _ _ _ _ success
  rw [Storage.extend_contract_data_ttl_spec] at success
  have durationNat : duration.toNat = liveUntil.toNat - time.sequence.toNat :=
    UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le ..) liveUntil.toNat_lt_size)
  have deadline : UInt32.ofNat (min (time.sequence.toNat + duration.toNat) time.maxLiveUntil.toNat) = liveUntil := by
    rw [durationNat, Nat.add_sub_of_le (UInt32.le_iff_toNat_le.mp live),
      Nat.min_eq_left (UInt32.le_iff_toNat_le.mp bounded), UInt32.ofNat_toNat]
  simp only [reduceCtorEq, ↓reduceIte, Nat.lt_irrefl, deadline] at success
  obtain ⟨entry, prepared, hMap⟩ := map_eq_ok success
  have found := Storage.prepare_ttl_entry _ _ _ _ _ _ prepared
  by_cases grows : entry.liveUntil < liveUntil
  · have near : entry.remaining time ≤ duration.toNat := by
      have := UInt32.lt_iff_toNat_lt.mp grows; simp only [Storage.TtlEntry.remaining, durationNat]; omega
    simp only [near, ↓reduceIte] at hMap; subst next
    refine ⟨by simp [Storage.valueAt, Storage.apply_ttl_at_slot _ _ _ _ found, found], ?_, others⟩
    unfold Storage.ttlAt; rw [Storage.apply_ttl_at_slot _ _ _ _ found, found]
    simp [grows, UInt32.lt_iff_toNat_lt.mp grows]
  · split at hMap
    · have keep : ¬ entry.liveUntil.toNat < liveUntil.toNat := mt UInt32.lt_iff_toNat_lt.mpr grows
      simp [Storage.applyTtl, keep] at hMap; subst next
      exact ⟨rfl, by simp [Storage.ttlAt, found, grows], fun _ _ => rfl⟩
    · subst next; exact ⟨rfl, by simp [Storage.ttlAt, found, grows], fun _ _ => rfl⟩

theorem write_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : Store) (owner spender : RuntimeVal) (amount : Int) (liveUntil : UInt32)
    (existing : Option AllowanceValue) (readOk : readEntry ctx store owner spender = .ok existing)
    (writes : ¬ (existing = none ∧ amount ≤ 0))
    (success : write ctx time store owner spender amount liveUntil = .ok next) :
    let slot := ctx.slot .temporary (key owner spender)
    let old := (existing.map (·.liveUntil)).getD 0
    let previousTtl := (store slot).elim (ctx.ttlForNewEntry .temporary) Storage.Entry.liveUntilLedger
    Fits amount ∧ Storage.valueAt next slot = some (encode ⟨amount, liveUntil⟩) ∧
      Storage.ttlAt next slot = (if 0 < amount ∧ old < liveUntil then
        previousTtl.map (fun previous => if previous < liveUntil then liveUntil else previous)
        else previousTtl) ∧
      ∀ other, other ≠ slot → next other = store other := by
  have valid : ¬(time.maxLiveUntil < liveUntil ∨ (0 < amount ∧ liveUntil < time.sequence)) := by
    intro invalid; rw [write_bad_deadline _ _ _ _ _ _ _ invalid] at success; contradiction
  have fits : Fits amount := by
    by_cases f : Fits amount; exact f
    simp [write, valid, readOk, writes, f, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at success
  simp only [write, valid, readOk, writes, fits, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
  obtain ⟨written, putErr, hNext⟩ := successfulBind success
  have effect := Storage.put_contract_data_effect _ _ _ _ _ _ (mapError_eq_ok putErr)
  by_cases extended : 0 < amount ∧ (existing.map (·.liveUntil)).getD 0 < liveUntil
  · have live := UInt32.not_lt.mp fun exp => valid (.inr ⟨extended.1, exp⟩)
    have bounded := UInt32.not_lt.mp fun ex => valid (.inl ex)
    simp only [extended] at hNext
    have changes := extend_physical_effect ctx time written next owner spender liveUntil live bounded (mapError_eq_ok hNext)
    refine ⟨fits, changes.1.trans effect.1, ?_, fun o d => (changes.2.2 o d).trans (effect.2.2 o d)⟩
    rw [ite_eq_left extended, changes.2.1, effect.2.1]
  · simp only [extended, ↓reduceIte, Except.ok.injEq] at hNext; subst next
    exact ⟨fits, effect.1, by rw [ite_eq_right extended, effect.2.1], effect.2.2⟩

theorem spend_live_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : Store) (owner spender : RuntimeVal) (quantity : Int)
    (value : AllowanceValue) (present : readEntry ctx store owner spender = .ok (some value))
    (live : time.sequence ≤ value.liveUntil) (positive : 0 < quantity)
    (success : spend ctx time store owner spender quantity = .ok next) :
    let slot := ctx.slot .temporary (key owner spender)
    quantity ≤ value.amount ∧
      Storage.valueAt next slot = some (encode { value with amount := value.amount - quantity }) ∧
      Storage.ttlAt next slot = Storage.ttlAt store slot ∧
      ∀ other, other ≠ slot → next other = store other := by
  have notExpired := UInt32.not_lt.mpr live
  have enough : ¬ value.amount < quantity := fun ins => by
    rw [spend_exceeds _ _ _ _ _ _ _ (read_live ctx time store owner spender value present live) ins] at success
    contradiction
  simp only [spend, present, available, notExpired, enough, positive, Bind.bind, Except.bind, ↓reduceIte] at success
  split at success <;> try contradiction
  have saved := write_effect ctx time store next owner spender (value.amount - quantity)
    value.liveUntil (some value) present (by simp) success
  have slotFound : ∃ record, store (ctx.slot .temporary (key owner spender)) = some record := by
    cases found : store (ctx.slot .temporary (key owner spender)) with
    | some record => exact ⟨record, rfl⟩
    | none =>
      cases acc : Storage.enforce ctx (ctx.slot .temporary (key owner spender)) .readOnly <;>
        simp [readEntry, readLedgerSlot, acc, found, Storage.valueAt, Except.mapError, Bind.bind,
          Except.bind, Option.mapM, Pure.pure, Except.pure] at present
  obtain ⟨record, slotFound⟩ := slotFound
  refine ⟨Int.le_of_not_gt enough, saved.2.1, ?_, saved.2.2.2⟩
  rw [saved.2.2.1]; unfold Storage.ttlAt; rw [slotFound]; simp

theorem write_preserves_other_slot {ctx : StorageContext} {time : Storage.LedgerTime}
    {store next : Store} {owner spender : RuntimeVal} {amount : Int} {liveUntil : UInt32}
    (success : write ctx time store owner spender amount liveUntil = .ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (outside : slot ≠ ctx.slot .temporary (key owner spender)) :
    next slot = store slot := by
  have valid : ¬(time.maxLiveUntil < liveUntil ∨ (0 < amount ∧ liveUntil < time.sequence)) := by
    intro invalid; rw [write_bad_deadline _ _ _ _ _ _ _ invalid] at success; contradiction
  have hW := success
  unfold write at hW; simp only [valid, ↓reduceIte, Bind.bind, Except.bind] at hW
  obtain ⟨existing, hR, hW⟩ := successfulBind hW
  by_cases hSkip : existing = none ∧ amount ≤ 0
  · simp only [hSkip.1, hSkip.2, and_self, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hW; subst next; rfl
  · exact (write_effect ctx time store next owner spender amount liveUntil existing hR hSkip success).2.2.2 slot outside

theorem write_preserves_non_temp {ctx : StorageContext} {time : Storage.LedgerTime}
    {store next : Store} {owner spender : RuntimeVal} {amount : Int} {liveUntil : UInt32}
    (success : write ctx time store owner spender amount liveUntil = .ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (nonTemp : slot.durability ≠ .temporary) :
    next slot = store slot :=
  write_preserves_other_slot success slot fun hEq => nonTemp (hEq ▸ rfl)

theorem spend_preserves_non_temp {ctx : StorageContext} {time : Storage.LedgerTime}
    {store next : Store} {owner spender : RuntimeVal} {amount : Int}
    (success : spend ctx time store owner spender amount = .ok next)
    (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (nonTemp : slot.durability ≠ .temporary) :
    next slot = store slot := by
  unfold spend at success
  obtain ⟨existing, _, success⟩ := successfulBind success
  by_cases hLt : available time existing < amount
  · simp [hLt, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at success
  · by_cases hPos : 0 < amount
    · cases existing with
      | none => simp [hLt, hPos, throw, throwThe, MonadExceptOf.throw] at success
      | some v =>
        simp only [hLt, hPos, ↓reduceIte] at success
        by_cases hFits : Fits (available time (some v) - amount)
        · simp only [hFits, ↓reduceIte] at success
          exact write_preserves_non_temp success slot nonTemp
        · simp [hFits, throw, throwThe, MonadExceptOf.throw] at success
    · simp only [hLt, hPos, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at success
      subst next; rfl

theorem read_after_write {ctx : StorageContext} {time : Storage.LedgerTime}
    {store written : Store} {owner spender : RuntimeVal} {amount allowed : Int} {liveUntil : UInt32}
    (wrote : write ctx time store owner spender amount liveUntil = .ok written)
    (readOk : read ctx time written owner spender = .ok allowed) :
    (allowed = 0 ∨ allowed = amount) ∧ Fits allowed := by
  have valid : ¬(time.maxLiveUntil < liveUntil ∨ (0 < amount ∧ liveUntil < time.sequence)) := by
    intro invalid; rw [write_bad_deadline _ _ _ _ _ _ _ invalid] at wrote; contradiction
  have hW := wrote
  unfold write at hW; simp only [valid, ↓reduceIte, Bind.bind, Except.bind] at hW
  obtain ⟨existing, hR0, hW⟩ := successfulBind hW
  by_cases hSkip : existing = none ∧ amount ≤ 0
  · simp only [hSkip.1, hSkip.2, and_self, ↓reduceIte, Pure.pure, Except.pure, Except.ok.injEq] at hW; subst written
    have hZero := read_missing ctx time store owner spender (hSkip.1 ▸ hR0)
    rw [hZero, Except.ok.injEq] at readOk; subst allowed
    exact ⟨Or.inl rfl, by decide⟩
  · obtain ⟨hFits, hVal, _, _⟩ := write_effect ctx time store written owner spender amount liveUntil existing hR0 hSkip wrote
    obtain ⟨opt, hEntry, hAvail⟩ := map_eq_ok readOk
    have hOpt : opt = some ⟨amount, liveUntil⟩ := by
      unfold readEntry readLedgerSlot at hEntry
      obtain ⟨rawOpt, hRaw, hDec⟩ := successfulBind hEntry
      obtain ⟨_, _, hPure⟩ := successfulBind hRaw
      simp only [Pure.pure, Except.pure, Except.ok.injEq] at hPure
      rw [hVal] at hPure; cases hPure
      simp only [Option.mapM, Functor.map, Except.map, decode_encode ⟨amount, liveUntil⟩ hFits, Except.ok.injEq] at hDec
      exact hDec.symm
    subst hOpt; unfold available at hAvail
    by_cases hExp : liveUntil < time.sequence
    · simp only [hExp, ↓reduceIte] at hAvail; subst allowed; exact ⟨Or.inl rfl, by decide⟩
    · simp only [hExp, ↓reduceIte] at hAvail; subst allowed; exact ⟨Or.inr rfl, hFits⟩

/-- Read after a live write: with a deadline not yet passed and a positive amount, the allowance
read back is exactly the amount written. -/
theorem read_after_write_live {ctx : StorageContext} {time : Storage.LedgerTime}
    {store written : Store} {owner spender : RuntimeVal} {amt allowed : Int} {liveUntil : UInt32}
    (hPos : 0 < amt) (hLive : ¬ liveUntil < time.sequence)
    (hW : write ctx time store owner spender amt liveUntil = .ok written)
    (hR : read ctx time written owner spender = .ok allowed) :
    allowed = amt := by
  have hValid : ¬(time.maxLiveUntil < liveUntil ∨ (0 < amt ∧ liveUntil < time.sequence)) := by
    intro hInv; rw [write_bad_deadline _ _ _ _ _ _ _ hInv] at hW; contradiction
  obtain ⟨existing, hR0⟩ : ∃ existing, readEntry ctx store owner spender = .ok existing := by
    unfold write at hW; simp only [hValid, ↓reduceIte, Bind.bind, Except.bind] at hW
    obtain ⟨existing, hR0, _⟩ := successfulBind hW; exact ⟨existing, hR0⟩
  have hSkip : ¬(existing = none ∧ amt ≤ 0) := fun h => by omega
  obtain ⟨hFits, hVal, _, _⟩ :=
    write_effect ctx time store written owner spender amt liveUntil existing hR0 hSkip hW
  obtain ⟨opt, hEntry, hAvail⟩ := map_eq_ok hR
  have hOpt : opt = some ⟨amt, liveUntil⟩ := by
    unfold readEntry readLedgerSlot at hEntry
    obtain ⟨rawOpt, hRaw, hDec⟩ := successfulBind hEntry
    obtain ⟨_, _, hPure⟩ := successfulBind hRaw
    simp only [Pure.pure, Except.pure, Except.ok.injEq] at hPure
    rw [hVal] at hPure; cases hPure
    simp only [Option.mapM, Functor.map, Except.map, decode_encode ⟨amt, liveUntil⟩ hFits,
      Except.ok.injEq] at hDec; exact hDec.symm
  subst hOpt; unfold available at hAvail
  simp only [hLive, ↓reduceIte] at hAvail; exact hAvail.symm

end SorobanLean.Host.SacAllowance
