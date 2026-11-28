import SorobanLean.Host.SacContractBalance

namespace SorobanLean.Host.SacAllowance

open SorobanLean.Wasm (Trap)
open GuestLedger (FrameStore StorageContext)
open SacContractBalance (Fits)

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

private def checkField (name : String) : RuntimeVal → Except Trap Unit
  | .symbol bytes =>
    if bytes = name.toUTF8 then .ok () else .error (.hostError 4 2)
  | _ => .error GuestObjects.unexpectedType

def decode (value : RuntimeVal) : Except Trap AllowanceValue := do
  let .map fields := value | throw GuestObjects.unexpectedType
  let [(a, amount), (b, deadline)] := fields | throw (.hostError 4 9)
  checkField "amount" a
  checkField "live_until_ledger" b
  let .int128 .signed amount := amount | throw GuestObjects.unexpectedType
  let .u32 deadline := deadline | throw GuestObjects.unexpectedType
  return ⟨amount.toInt, UInt32.ofBitVec deadline⟩

@[simp] theorem decode_encode (value : AllowanceValue) (fits : Fits value.amount) :
    decode (encode value) = .ok value := by
  have amount : (BitVec.ofInt 128 value.amount).toInt = value.amount :=
    BitVec.toInt_ofInt_eq_self (by decide) fits.1 fits.2
  cases value
  simp_all [encode, decode, checkField, Bind.bind, Except.bind, Pure.pure, Except.pure]

def readEntry (ctx : StorageContext) (store : FrameStore) (owner spender : RuntimeVal) :
    Except Trap (Option AllowanceValue) := do
  let slot := ctx.slot .temporary (key owner spender)
  (Storage.enforce ctx slot .readOnly).mapError GuestStorage.errorTrap
  (Storage.valueAt store slot).mapM (decode ∘ (·.value))

/-- An allowance's recorded deadline is inclusive. The host has already discarded
    expired temporary ledger entries before the model observes them. -/
def available (time : Storage.LedgerTime) : Option AllowanceValue → Int
  | none => 0
  | some value => if value.liveUntil < time.sequence then 0 else value.amount

def read (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner spender : RuntimeVal) : Except Trap Int :=
  (readEntry ctx store owner spender).map (available time)

private def extendPhysical (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner spender : RuntimeVal) (liveUntil : UInt32) : Except Storage.Error FrameStore :=
  let duration := UInt32.ofNat (liveUntil.toNat - time.sequence.toNat)
  Storage.extendContractDataTtl ctx store time .temporary (key owner spender) duration duration

/-- Shortening the recorded deadline and clearing the amount both preserve the physical TTL. -/
def write (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner spender : RuntimeVal) (amount : Int) (liveUntil : UInt32) : Except Trap FrameStore := do
  if time.maxLiveUntil < liveUntil ∨ (0 < amount ∧ liveUntil < time.sequence) then
    throw (.hostError 0 9)
  let existing ← readEntry ctx store owner spender
  if existing = none ∧ amount ≤ 0 then
    return store
  unless Fits amount do throw (.hostError 0 12)
  let value : AllowanceValue := ⟨amount, liveUntil⟩
  let written ← (Storage.putContractData ctx store .temporary (key owner spender)
    ⟨encode value, none⟩).mapError GuestStorage.errorTrap
  let old := (existing.map (·.liveUntil)).getD 0
  if 0 < amount ∧ old < liveUntil then
    (extendPhysical ctx time written owner spender liveUntil).mapError GuestStorage.errorTrap
  else
    return written

def spend (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner spender : RuntimeVal) (amount : Int) : Except Trap FrameStore := do
  let existing ← readEntry ctx store owner spender
  let allowed := available time existing
  if allowed < amount then throw (.hostError 0 9)
  if 0 < amount then
    let some value := existing | throw (GuestStorage.errorTrap .missingValue)
    let remaining := allowed - amount
    if Fits remaining then write ctx time store owner spender remaining value.liveUntil
    else throw (.hostError 0 12)
  else
    return store

theorem read_missing (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner spender : RuntimeVal) (missing : readEntry ctx store owner spender = .ok none) :
    read ctx time store owner spender = .ok 0 := by
  simp [read, missing, available, Except.map]

theorem read_expired (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner spender : RuntimeVal) (value : AllowanceValue)
    (present : readEntry ctx store owner spender = .ok (some value))
    (expired : value.liveUntil < time.sequence) :
    read ctx time store owner spender = .ok 0 := by
  simp [read, present, available, expired, Except.map]

theorem read_live (ctx : StorageContext) (time : Storage.LedgerTime) (store : FrameStore)
    (owner spender : RuntimeVal) (value : AllowanceValue)
    (present : readEntry ctx store owner spender = .ok (some value))
    (live : time.sequence ≤ value.liveUntil) :
    read ctx time store owner spender = .ok value.amount := by
  simp [read, present, available, UInt32.not_lt.mpr live, Except.map]

theorem read_outside_footprint (ctx : StorageContext) (store : FrameStore)
    (owner spender : RuntimeVal) (outside : ctx.footprint (ctx.slot .temporary (key owner spender)) = none) :
    readEntry ctx store owner spender = .error (.hostError 3 5) := by
  have denied := Storage.enforce_ledger_outside_footprint ctx
    (ctx.slot .temporary (key owner spender)) .readOnly (by simp [Storage.Context.slot]) outside
  simp [readEntry, denied, GuestStorage.errorTrap, Bind.bind, Except.bind, Except.mapError]

theorem write_bad_deadline (ctx : StorageContext) (time : Storage.LedgerTime)
    (store : FrameStore) (owner spender : RuntimeVal) (amount : Int) (liveUntil : UInt32)
    (invalid : time.maxLiveUntil < liveUntil ∨ (0 < amount ∧ liveUntil < time.sequence)) :
    write ctx time store owner spender amount liveUntil = .error (.hostError 0 9) := by
  simp [write, invalid, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem write_zero_missing (ctx : StorageContext) (time : Storage.LedgerTime)
    (store : FrameStore) (owner spender : RuntimeVal) (liveUntil : UInt32)
    (missing : readEntry ctx store owner spender = .ok none)
    (fits : liveUntil ≤ time.maxLiveUntil) :
    write ctx time store owner spender 0 liveUntil = .ok store := by
  simp [write, missing, UInt32.not_lt.mpr fits, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem spend_exceeds (ctx : StorageContext) (time : Storage.LedgerTime)
    (store : FrameStore) (owner spender : RuntimeVal) (amount allowed : Int)
    (readOk : read ctx time store owner spender = .ok allowed) (insufficient : allowed < amount) :
    spend ctx time store owner spender amount = .error (.hostError 0 9) := by
  cases found : readEntry ctx store owner spender with
  | error error => simp [read, found, Except.map] at readOk
  | ok entry =>
    simp only [read, found, Except.map, Except.ok.injEq] at readOk
    simp [spend, found, readOk, insufficient, Bind.bind, Except.bind,
      throw, throwThe, MonadExceptOf.throw]

theorem spend_zero (ctx : StorageContext) (time : Storage.LedgerTime)
    (store : FrameStore) (owner spender : RuntimeVal) (allowed : Int)
    (readOk : read ctx time store owner spender = .ok allowed) (nonnegative : 0 ≤ allowed) :
    spend ctx time store owner spender 0 = .ok store := by
  cases found : readEntry ctx store owner spender with
  | error error => simp [read, found, Except.map] at readOk
  | ok entry =>
    simp only [read, found, Except.map, Except.ok.injEq] at readOk
    simp [spend, found, readOk, Int.not_lt.mpr nonnegative,
      Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem extend_physical_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : FrameStore) (owner spender : RuntimeVal) (liveUntil : UInt32)
    (live : time.sequence ≤ liveUntil) (bounded : liveUntil ≤ time.maxLiveUntil)
    (success : extendPhysical ctx time store owner spender liveUntil = .ok next) :
    let slot := ctx.slot .temporary (key owner spender)
    Storage.valueAt next slot = Storage.valueAt store slot ∧
      Storage.ttlAt next slot =
        (Storage.ttlAt store slot).map (fun old => if old < liveUntil then liveUntil else old) ∧
      ∀ other, other ≠ slot → next other = store other := by
  let slot := ctx.slot .temporary (key owner spender)
  let duration := UInt32.ofNat (liveUntil.toNat - time.sequence.toNat)
  change Storage.extendContractDataTtl ctx store time .temporary (key owner spender)
    duration duration = .ok next at success
  have others := Storage.extend_contract_data_ttl_other_slot _ _ _ _ _ _ _ _ success
  rw [Storage.extend_contract_data_ttl_spec] at success
  have durationNat : duration.toNat = liveUntil.toNat - time.sequence.toNat := by
    exact UInt32.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt (Nat.sub_le ..) liveUntil.toNat_lt_size)
  have sum : time.sequence.toNat + duration.toNat = liveUntil.toNat := by
    rw [durationNat, Nat.add_sub_of_le (UInt32.le_iff_toNat_le.mp live)]
  have deadline : UInt32.ofNat
      (min (time.sequence.toNat + duration.toNat) time.maxLiveUntil.toNat) = liveUntil := by
    rw [sum, Nat.min_eq_left (UInt32.le_iff_toNat_le.mp bounded), UInt32.ofNat_toNat]
  simp only [reduceCtorEq, ↓reduceIte, Nat.lt_irrefl, deadline] at success
  change (Storage.prepareTtl ctx store time slot duration).map (fun entry =>
    if entry.remaining time ≤ duration.toNat then Storage.applyTtl store slot entry liveUntil
    else store) = .ok next at success
  cases prepared : Storage.prepareTtl ctx store time slot duration with
  | error error => simp [prepared, Except.map] at success
  | ok entry =>
    have found := Storage.prepare_ttl_entry _ _ _ _ _ _ prepared
    simp only [prepared, Except.map, Except.ok.injEq] at success
    change Storage.valueAt next slot = Storage.valueAt store slot ∧
      Storage.ttlAt next slot =
        (Storage.ttlAt store slot).map (fun old => if old < liveUntil then liveUntil else old) ∧
      ∀ other, other ≠ slot → next other = store other
    by_cases grows : entry.liveUntil < liveUntil
    · have near : entry.remaining time ≤ duration.toNat := by
        have older := UInt32.lt_iff_toNat_lt.mp grows
        simp only [Storage.TtlEntry.remaining, durationNat]
        omega
      simp only [near, ↓reduceIte] at success
      subst next
      refine ⟨?_, ?_, others⟩
      · rw [Storage.valueAt, Storage.apply_ttl_at_slot _ _ _ _ found, Storage.valueAt, found]
        rfl
      · unfold Storage.ttlAt
        rw [Storage.apply_ttl_at_slot _ _ _ _ found, found]
        simp [grows, UInt32.lt_iff_toNat_lt.mp grows]
    · by_cases near : entry.remaining time ≤ duration.toNat
      · simp only [near, ↓reduceIte] at success
        have keep : ¬ entry.liveUntil.toNat < liveUntil.toNat :=
          mt UInt32.lt_iff_toNat_lt.mpr grows
        simp [Storage.applyTtl, keep] at success
        subst next
        exact ⟨rfl, by simp [Storage.ttlAt, found, grows], fun _ _ => rfl⟩
      · simp [near] at success
        subst next
        exact ⟨rfl, by simp [Storage.ttlAt, found, grows], fun _ _ => rfl⟩

theorem write_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : FrameStore) (owner spender : RuntimeVal) (amount : Int) (liveUntil : UInt32)
    (existing : Option AllowanceValue) (readOk : readEntry ctx store owner spender = .ok existing)
    (writes : ¬ (existing = none ∧ amount ≤ 0))
    (success : write ctx time store owner spender amount liveUntil = .ok next) :
    let slot := ctx.slot .temporary (key owner spender)
    let old := (existing.map (·.liveUntil)).getD 0
    let previousTtl := (store slot).elim (ctx.ttlForNewEntry .temporary) Storage.Entry.liveUntilLedger
    Fits amount ∧
      Storage.valueAt next slot = some ⟨encode ⟨amount, liveUntil⟩, none⟩ ∧
      Storage.ttlAt next slot = (if 0 < amount ∧ old < liveUntil then
        previousTtl.map (fun previous => if previous < liveUntil then liveUntil else previous)
        else previousTtl) ∧
      ∀ other, other ≠ slot → next other = store other := by
  have valid : ¬(time.maxLiveUntil < liveUntil ∨ (0 < amount ∧ liveUntil < time.sequence)) := by
    intro invalid
    rw [write_bad_deadline _ _ _ _ _ _ _ invalid] at success
    contradiction
  have fits : Fits amount := by
    by_cases fits : Fits amount
    · exact fits
    · simp [write, valid, readOk, writes, fits, Bind.bind, Except.bind,
        throw, throwThe, MonadExceptOf.throw] at success
  simp only [write, valid, readOk, writes, fits, ↓reduceIte, Bind.bind, Except.bind,
    Pure.pure, Except.pure] at success
  cases put : Storage.putContractData ctx store .temporary (key owner spender)
      ⟨encode ⟨amount, liveUntil⟩, none⟩ with
  | error error => simp [put, Except.mapError] at success
  | ok written =>
    have effect := Storage.put_contract_data_effect _ _ _ _ _ _ put
    simp only [put, Except.mapError] at success
    by_cases extended : 0 < amount ∧ (existing.map (·.liveUntil)).getD 0 < liveUntil
    · have live : time.sequence ≤ liveUntil := by
        apply UInt32.not_lt.mp
        intro expired
        exact valid (.inr ⟨extended.1, expired⟩)
      have bounded := UInt32.not_lt.mp (fun ex => valid (.inl ex))
      cases result : extendPhysical ctx time written owner spender liveUntil with
      | error error => simp [extended, result] at success
      | ok final =>
        simp [extended, result] at success
        subst next
        have changes := extend_physical_effect ctx time written final owner spender liveUntil
          live bounded result
        refine ⟨fits, changes.1.trans effect.1, ?_, ?_⟩
        · rw [ite_eq_left extended, changes.2.1, effect.2.1]
        · exact fun other different => (changes.2.2 other different).trans (effect.2.2 other different)
    · simp only [extended, ↓reduceIte, Except.ok.injEq] at success
      subst next
      refine ⟨fits, effect.1, ?_, effect.2.2⟩
      rw [ite_eq_right extended, effect.2.1]

theorem spend_live_effect (ctx : StorageContext) (time : Storage.LedgerTime)
    (store next : FrameStore) (owner spender : RuntimeVal) (quantity : Int)
    (value : AllowanceValue) (present : readEntry ctx store owner spender = .ok (some value))
    (live : time.sequence ≤ value.liveUntil) (positive : 0 < quantity)
    (success : spend ctx time store owner spender quantity = .ok next) :
    let slot := ctx.slot .temporary (key owner spender)
    quantity ≤ value.amount ∧
      Storage.valueAt next slot = some ⟨encode { value with amount := value.amount - quantity }, none⟩ ∧
      Storage.ttlAt next slot = Storage.ttlAt store slot ∧
      ∀ other, other ≠ slot → next other = store other := by
  have notExpired := UInt32.not_lt.mpr live
  have enough : ¬ value.amount < quantity := by
    intro insufficient
    have readOk := read_live ctx time store owner spender value present live
    rw [spend_exceeds _ _ _ _ _ _ _ readOk insufficient] at success
    contradiction
  simp only [spend, present, available, notExpired, enough, positive, Bind.bind, Except.bind,
    ↓reduceIte] at success
  by_cases fits : Fits (value.amount - quantity)
  · simp only [fits, ↓reduceIte] at success
    have saved := write_effect ctx time store next owner spender (value.amount - quantity)
      value.liveUntil (some value) present (by simp) success
    have slotFound : ∃ record, store (ctx.slot .temporary (key owner spender)) = some record := by
      cases found : store (ctx.slot .temporary (key owner spender)) with
      | none =>
        cases access : Storage.enforce ctx (ctx.slot .temporary (key owner spender)) .readOnly <;>
          simp [readEntry, access, found, Storage.valueAt, Except.mapError, Bind.bind,
            Except.bind, Option.mapM, Pure.pure, Except.pure] at present
      | some record => exact ⟨record, rfl⟩
    obtain ⟨record, slotFound⟩ := slotFound
    refine ⟨Int.le_of_not_gt enough, saved.2.1, ?_, saved.2.2.2⟩
    rw [saved.2.2.1]
    unfold Storage.ttlAt
    rw [slotFound]
    simp
  · simp [fits, throw, throwThe, MonadExceptOf.throw] at success

end SorobanLean.Host.SacAllowance
