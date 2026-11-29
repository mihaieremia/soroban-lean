import Std

namespace SorobanLean.Host.Storage

inductive Durability where
  | temporary
  | persistent
  | instance
  deriving DecidableEq, Repr

structure Slot (ContractId Key : Type) where
  contract : ContractId
  durability : Durability
  key : Key
  deriving DecidableEq, Repr

structure Entry (Value : Type) where
  value : Value
  liveUntilLedger : Option UInt32
  deriving DecidableEq, Repr

abbrev State (ContractId Key Value : Type) :=
  Slot ContractId Key → Option (Entry Value)

inductive Access where
  | readOnly
  | readWrite
  deriving DecidableEq, Repr

inductive Error where
  | missingValue
  | exceededLimit
  | invalidAction
  | invalidInput
  | storageInternalError
  | contextInternalError
  deriving DecidableEq, Repr

/--
The enforcing-mode storage projection after host-value validation, canonical
key decoding, and instance resolution. Ledger entries are already restored or
absent for this invocation.

These effects belong to host functions and are not fields of `Context` or `State`:

* Instance flush is `Host::persist_instance_storage`. On frame pop it writes a
  modified instance map into the contract-instance ledger entry through
  `Host::store_contract_instance`. Instance data here stays in slots of
  durability `instance`.
* Recording mode is `Footprint::record_access`, called from
  `Storage::put_opt_helper` and `Storage::prepare_read_only_access` in
  `FootprintMode::Recording`. `enforce` only reads `footprint`.
* Restoration of an expired entry is `Storage::handle_maybe_expired_entry`.
  `prepareTtl` accepts an entry only when `liveUntil ≥ sequence`.
* Budget charges are `Budget::charge`, reached from `MeteredOrdMap`
  (`charge_access`, `charge_scan`, `charge_binsearch`) through
  `Host::budget_ref` on `Storage::put`, `get`, `has`, `del`, `extend_ttl`,
  and `extend_ttl_v2`. `Host::charge_budget` is that same charge.
-/
structure Context (ContractId Key : Type) where
  currentContract : ContractId
  footprint : Slot ContractId Key → Option Access
  temporaryMinLiveUntil : UInt32
  persistentMinLiveUntil : UInt32

variable {ContractId Key Value : Type}

def Context.slot (ctx : Context ContractId Key) (durability : Durability) (key : Key) :
    Slot ContractId Key :=
  ⟨ctx.currentContract, durability, key⟩

def Context.ttlForNewEntry (ctx : Context ContractId Key) : Durability → Option UInt32
  | .temporary => some ctx.temporaryMinLiveUntil
  | .persistent => some ctx.persistentMinLiveUntil
  | .instance => none

def Access.permits (requested : Access) (declared : Option Access) : Bool :=
  match declared, requested with
  | some .readWrite, _ => true
  | some .readOnly, .readOnly => true
  | _, _ => false

def enforce (ctx : Context ContractId Key) (slot : Slot ContractId Key)
    (requested : Access) : Except Error Unit :=
  if slot.durability = .instance || requested.permits (ctx.footprint slot) then
    .ok ()
  else
    .error .exceededLimit

theorem enforce_instance (ctx : Context ContractId Key) (key : Key) (access : Access) :
    enforce ctx (ctx.slot .instance key) access = .ok () := by
  simp [enforce, Context.slot]

theorem enforce_read_of_write (ctx : Context ContractId Key) (slot : Slot ContractId Key)
    (h : enforce ctx slot .readWrite = .ok ()) :
    enforce ctx slot .readOnly = .ok () := by
  unfold enforce at *
  cases hdeclared : ctx.footprint slot with
  | none => simpa [hdeclared, Access.permits] using h
  | some access => cases access <;> simp_all [Access.permits]

theorem enforce_ledger_outside_footprint (ctx : Context ContractId Key)
    (slot : Slot ContractId Key) (access : Access)
    (hledger : slot.durability ≠ .instance) (hfootprint : ctx.footprint slot = none) :
    enforce ctx slot access = .error .exceededLimit := by
  simp [enforce, hledger, hfootprint, Access.permits]

theorem enforce_ledger_read_only (ctx : Context ContractId Key) (slot : Slot ContractId Key)
    (hledger : slot.durability ≠ .instance) (hfootprint : ctx.footprint slot = some .readOnly) :
    enforce ctx slot .readOnly = .ok () ∧ enforce ctx slot .readWrite = .error .exceededLimit := by
  simp [enforce, hledger, hfootprint, Access.permits]

/-- Access checks read the footprint entry of this slot. `Footprint::record_access`
    grows the footprint in recording mode; that update is not an output of `enforce`. -/
theorem enforce_depends_on_slot_only (ctx₁ ctx₂ : Context ContractId Key)
    (slot : Slot ContractId Key) (access : Access)
    (h : ctx₁.footprint slot = ctx₂.footprint slot) :
    enforce ctx₁ slot access = enforce ctx₂ slot access := by
  simp [enforce, h]

def valueAt (state : State ContractId Key Value) (slot : Slot ContractId Key) : Option Value :=
  (state slot).map Entry.value

def ttlAt (state : State ContractId Key Value) (slot : Slot ContractId Key) : Option UInt32 :=
  (state slot).bind Entry.liveUntilLedger

def updateSlot [DecidableEq ContractId] [DecidableEq Key] (state : State ContractId Key Value)
    (slot : Slot ContractId Key) (entry : Option (Entry Value)) : State ContractId Key Value :=
  fun other => if other = slot then entry else state other

@[simp] theorem update_slot_same [DecidableEq ContractId] [DecidableEq Key]
    (state : State ContractId Key Value) (slot : Slot ContractId Key) (entry : Option (Entry Value)) :
    updateSlot state slot entry slot = entry := by
  simp [updateSlot]

theorem update_slot_other [DecidableEq ContractId] [DecidableEq Key]
    (state : State ContractId Key Value) (slot other : Slot ContractId Key)
    (entry : Option (Entry Value)) (hne : other ≠ slot) :
    updateSlot state slot entry other = state other := by
  simp [updateSlot, hne]

def putContractData [DecidableEq ContractId] [DecidableEq Key] (ctx : Context ContractId Key)
    (state : State ContractId Key Value) (durability : Durability) (key : Key)
    (value : Value) : Except Error (State ContractId Key Value) := do
  let slot := ctx.slot durability key
  enforce ctx slot .readWrite
  let liveUntil := match state slot with
    | some previous => previous.liveUntilLedger
    | none => ctx.ttlForNewEntry durability
  return updateSlot state slot (some ⟨value, liveUntil⟩)

def getContractData (ctx : Context ContractId Key) (state : State ContractId Key Value)
    (durability : Durability) (key : Key) : Except Error Value := do
  let slot := ctx.slot durability key
  enforce ctx slot .readOnly
  match valueAt state slot with
  | some value => return value
  | none => throw .missingValue

def hasContractData (ctx : Context ContractId Key) (state : State ContractId Key Value)
    (durability : Durability) (key : Key) : Except Error Bool := do
  let slot := ctx.slot durability key
  enforce ctx slot .readOnly
  return (valueAt state slot).isSome

def delContractData [DecidableEq ContractId] [DecidableEq Key] (ctx : Context ContractId Key)
    (state : State ContractId Key Value) (durability : Durability) (key : Key) :
    Except Error (State ContractId Key Value) := do
  let slot := ctx.slot durability key
  enforce ctx slot .readWrite
  return updateSlot state slot none

theorem put_contract_data_spec [DecidableEq ContractId] [DecidableEq Key]
    (ctx : Context ContractId Key) (state : State ContractId Key Value)
    (durability : Durability) (key : Key) (value : Value) :
    putContractData ctx state durability key value =
      match enforce ctx (ctx.slot durability key) .readWrite with
      | .error error => .error error
      | .ok () =>
        let slot := ctx.slot durability key
        let ttl := (state slot).elim (ctx.ttlForNewEntry durability) Entry.liveUntilLedger
        .ok (updateSlot state slot (some ⟨value, ttl⟩)) := by
  cases haccess : enforce ctx (ctx.slot durability key) .readWrite with
  | error error => simp [putContractData, haccess] <;> rfl
  | ok success =>
    cases success
    cases hentry : state (ctx.slot durability key) <;>
      simp [putContractData, haccess, hentry] <;> rfl

theorem get_contract_data_spec (ctx : Context ContractId Key) (state : State ContractId Key Value)
    (durability : Durability) (key : Key) :
    getContractData ctx state durability key =
      match enforce ctx (ctx.slot durability key) .readOnly with
      | .error error => .error error
      | .ok () =>
        match valueAt state (ctx.slot durability key) with
        | some value => .ok value
        | none => .error .missingValue := by
  cases haccess : enforce ctx (ctx.slot durability key) .readOnly with
  | error error => simp [getContractData, haccess] <;> rfl
  | ok success =>
    cases success
    cases hvalue : valueAt state (ctx.slot durability key) <;>
      simp [getContractData, haccess, hvalue] <;> rfl

theorem has_contract_data_spec (ctx : Context ContractId Key) (state : State ContractId Key Value)
    (durability : Durability) (key : Key) :
    hasContractData ctx state durability key =
      (enforce ctx (ctx.slot durability key) .readOnly).map
        (fun _ => (valueAt state (ctx.slot durability key)).isSome) := by
  cases haccess : enforce ctx (ctx.slot durability key) .readOnly <;>
    simp [hasContractData, haccess, Except.map] <;> rfl

theorem del_contract_data_spec [DecidableEq ContractId] [DecidableEq Key]
    (ctx : Context ContractId Key) (state : State ContractId Key Value)
    (durability : Durability) (key : Key) :
    delContractData ctx state durability key =
      (enforce ctx (ctx.slot durability key) .readWrite).map
        (fun _ => updateSlot state (ctx.slot durability key) none) := by
  cases haccess : enforce ctx (ctx.slot durability key) .readWrite <;>
    simp [delContractData, haccess, Except.map] <;> rfl

theorem write_access_of_put_contract_data_ok [DecidableEq ContractId] [DecidableEq Key]
    (ctx : Context ContractId Key) (state next : State ContractId Key Value)
    (durability : Durability) (key : Key) (value : Value)
    (h : putContractData ctx state durability key value = .ok next) :
    enforce ctx (ctx.slot durability key) .readWrite = .ok () := by
  rw [put_contract_data_spec] at h
  cases haccess : enforce ctx (ctx.slot durability key) .readWrite with
  | error error => simp [haccess] at h
  | ok success =>
    cases success
    rfl

theorem write_access_of_del_contract_data_ok [DecidableEq ContractId] [DecidableEq Key]
    (ctx : Context ContractId Key) (state next : State ContractId Key Value)
    (durability : Durability) (key : Key)
    (h : delContractData ctx state durability key = .ok next) :
    enforce ctx (ctx.slot durability key) .readWrite = .ok () := by
  rw [del_contract_data_spec] at h
  cases haccess : enforce ctx (ctx.slot durability key) .readWrite with
  | error error => simp [haccess, Except.map] at h
  | ok success =>
    cases success
    rfl

theorem put_contract_data_effect [DecidableEq ContractId] [DecidableEq Key]
    (ctx : Context ContractId Key) (state next : State ContractId Key Value)
    (durability : Durability) (key : Key) (value : Value)
    (h : putContractData ctx state durability key value = .ok next) :
    let slot := ctx.slot durability key
    valueAt next slot = some value ∧
      ttlAt next slot = (state slot).elim (ctx.ttlForNewEntry durability) Entry.liveUntilLedger ∧
      ∀ other, other ≠ slot → next other = state other := by
  rw [put_contract_data_spec] at h
  cases haccess : enforce ctx (ctx.slot durability key) .readWrite with
  | error error => simp [haccess] at h
  | ok success =>
    cases success
    simp only [haccess, Except.ok.injEq] at h
    subst next
    refine ⟨by simp [valueAt], by simp [ttlAt], ?_⟩
    intro other hne
    exact update_slot_other _ _ _ _ hne

theorem del_contract_data_effect [DecidableEq ContractId] [DecidableEq Key]
    (ctx : Context ContractId Key) (state next : State ContractId Key Value)
    (durability : Durability) (key : Key)
    (h : delContractData ctx state durability key = .ok next) :
    let slot := ctx.slot durability key
    next slot = none ∧ ∀ other, other ≠ slot → next other = state other := by
  rw [del_contract_data_spec] at h
  cases haccess : enforce ctx (ctx.slot durability key) .readWrite with
  | error error => simp [haccess, Except.map] at h
  | ok success =>
    simp only [haccess, Except.map, Except.ok.injEq] at h
    subst next
    refine ⟨by simp, ?_⟩
    intro other hne
    exact update_slot_other _ _ _ _ hne

/-- A successful instance write leaves every temporary and persistent slot unchanged.
    `Host::persist_instance_storage` would also write the contract-instance ledger entry. -/
theorem instance_put_leaves_ledger_slots [DecidableEq ContractId] [DecidableEq Key]
    (ctx : Context ContractId Key) (state next : State ContractId Key Value)
    (key : Key) (value : Value)
    (h : putContractData ctx state .instance key value = .ok next) :
    ∀ slot, slot.durability ≠ .instance → next slot = state slot := by
  intro slot hdur
  have hne : slot ≠ ctx.slot .instance key := by
    intro same
    subst same
    exact hdur rfl
  exact (put_contract_data_effect ctx state next .instance key value h).2.2 slot hne

/-- A successful instance delete leaves every temporary and persistent slot unchanged. -/
theorem instance_del_leaves_ledger_slots [DecidableEq ContractId] [DecidableEq Key]
    (ctx : Context ContractId Key) (state next : State ContractId Key Value) (key : Key)
    (h : delContractData ctx state .instance key = .ok next) :
    ∀ slot, slot.durability ≠ .instance → next slot = state slot := by
  intro slot hdur
  have hne : slot ≠ ctx.slot .instance key := by
    intro same
    subst same
    exact hdur rfl
  exact (del_contract_data_effect ctx state next .instance key h).2 slot hne

structure LedgerTime where
  sequence : UInt32
  maxLiveUntil : UInt32

structure TtlEntry (Value : Type) where
  value : Value
  liveUntil : UInt32

def TtlEntry.remaining (entry : TtlEntry Value) (time : LedgerTime) : Nat :=
  entry.liveUntil.toNat - time.sequence.toNat

def prepareTtl (ctx : Context ContractId Key) (state : State ContractId Key Value)
    (time : LedgerTime) (slot : Slot ContractId Key) (extendTo : UInt32) :
    Except Error (TtlEntry Value) :=
  match enforce ctx slot .readOnly with
  | .error error => .error error
  | .ok () =>
    match state slot with
    | none => .error .missingValue
    | some ⟨_, none⟩ => .error .storageInternalError
    | some ⟨value, some oldLiveUntil⟩ =>
      if oldLiveUntil.toNat < time.sequence.toNat then .error .storageInternalError
      else if slot.durability = .temporary ∧
          time.maxLiveUntil.toNat - time.sequence.toNat < extendTo.toNat then .error .invalidAction
      else .ok ⟨value, oldLiveUntil⟩

theorem prepare_ttl_entry (ctx : Context ContractId Key) (state : State ContractId Key Value)
    (time : LedgerTime) (slot : Slot ContractId Key) (extendTo : UInt32) (entry : TtlEntry Value)
    (h : prepareTtl ctx state time slot extendTo = .ok entry) :
    state slot = some ⟨entry.value, some entry.liveUntil⟩ := by
  unfold prepareTtl at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · contradiction
    · rename_i value liveUntil hslot
      split at h
      · contradiction
      · split at h
        · contradiction
        · cases h
          exact hslot

/-- A prepared entry is still live. `Storage::handle_maybe_expired_entry` is the
    recording-mode restoration that would bump an earlier `liveUntil`. -/
theorem prepare_ttl_requires_live (ctx : Context ContractId Key) (state : State ContractId Key Value)
    (time : LedgerTime) (slot : Slot ContractId Key) (extendTo : UInt32) (entry : TtlEntry Value)
    (h : prepareTtl ctx state time slot extendTo = .ok entry) :
    state slot = some ⟨entry.value, some entry.liveUntil⟩ ∧
      time.sequence.toNat ≤ entry.liveUntil.toNat := by
  unfold prepareTtl at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · contradiction
    · rename_i value liveUntil hslot
      split at h
      · contradiction
      · rename_i hlive
        split at h
        · contradiction
        · cases h
          exact ⟨hslot, Nat.not_lt.mp hlive⟩

def applyTtl [DecidableEq ContractId] [DecidableEq Key] (state : State ContractId Key Value)
    (slot : Slot ContractId Key) (entry : TtlEntry Value) (newLiveUntil : UInt32) :
    State ContractId Key Value :=
  if entry.liveUntil.toNat < newLiveUntil.toNat then
    updateSlot state slot (some ⟨entry.value, some newLiveUntil⟩)
  else
    state

def extendContractDataTtl [DecidableEq ContractId] [DecidableEq Key]
    (ctx : Context ContractId Key) (state : State ContractId Key Value) (time : LedgerTime)
    (durability : Durability) (key : Key) (threshold extendTo : UInt32) :
    Except Error (State ContractId Key Value) := do
  if durability = .instance then throw .invalidAction
  if extendTo.toNat < threshold.toNat then throw .invalidInput
  let slot := ctx.slot durability key
  let entry ← prepareTtl ctx state time slot extendTo
  if entry.remaining time ≤ threshold.toNat then
    let candidate := min (time.sequence.toNat + extendTo.toNat) time.maxLiveUntil.toNat
    return applyTtl state slot entry (UInt32.ofNat candidate)
  else
    return state

def extendContractDataTtlV2 [DecidableEq ContractId] [DecidableEq Key]
    (ctx : Context ContractId Key) (state : State ContractId Key Value) (time : LedgerTime)
    (durability : Durability) (key : Key) (extendTo minExtension maxExtension : UInt32) :
    Except Error (State ContractId Key Value) := do
  if durability = .instance then throw .invalidAction
  if maxExtension.toNat < minExtension.toNat then throw .invalidInput
  let slot := ctx.slot durability key
  let entry ← prepareTtl ctx state time slot extendTo
  let extension := min (min (extendTo.toNat - entry.remaining time) maxExtension.toNat)
    (time.maxLiveUntil.toNat - entry.liveUntil.toNat)
  if extension < minExtension.toNat then return state
  let candidate := entry.liveUntil.toNat + extension
  if 2^32 ≤ candidate then throw .contextInternalError
  return applyTtl state slot entry (UInt32.ofNat candidate)

theorem apply_ttl_other_slot [DecidableEq ContractId] [DecidableEq Key]
    (state : State ContractId Key Value) (slot other : Slot ContractId Key)
    (entry : TtlEntry Value) (deadline : UInt32) (hother : other ≠ slot) :
    applyTtl state slot entry deadline other = state other := by
  unfold applyTtl
  split
  · exact update_slot_other _ _ _ _ hother
  · rfl

theorem apply_ttl_at_slot [DecidableEq ContractId] [DecidableEq Key]
    (state : State ContractId Key Value) (slot : Slot ContractId Key)
    (entry : TtlEntry Value) (deadline : UInt32)
    (hentry : state slot = some ⟨entry.value, some entry.liveUntil⟩) :
    applyTtl state slot entry deadline slot =
      some ⟨entry.value, some (if entry.liveUntil.toNat < deadline.toNat then deadline
        else entry.liveUntil)⟩ := by
  unfold applyTtl
  split <;> simp_all

theorem extend_contract_data_ttl_spec [DecidableEq ContractId] [DecidableEq Key]
    (ctx : Context ContractId Key) (state : State ContractId Key Value) (time : LedgerTime)
    (durability : Durability) (key : Key) (threshold extendTo : UInt32) :
    let slot := ctx.slot durability key
    extendContractDataTtl ctx state time durability key threshold extendTo =
      if durability = .instance then
        .error .invalidAction
      else if extendTo.toNat < threshold.toNat then
        .error .invalidInput
      else
        (prepareTtl ctx state time slot extendTo).map fun entry =>
          if entry.remaining time ≤ threshold.toNat then
            let deadline := min (time.sequence.toNat + extendTo.toNat) time.maxLiveUntil.toNat
            applyTtl state slot entry (UInt32.ofNat deadline)
          else
            state := by
  by_cases hd : durability = .instance
  · simp [extendContractDataTtl, hd] <;> rfl
  · by_cases ht : extendTo.toNat < threshold.toNat
    · simp [extendContractDataTtl, hd, ht] <;> rfl
    · cases hp : prepareTtl ctx state time (ctx.slot durability key) extendTo with
      | error error => simp [extendContractDataTtl, hd, ht, hp, Except.map] <;> rfl
      | ok entry =>
        by_cases he : entry.remaining time ≤ threshold.toNat <;>
          simp [extendContractDataTtl, hd, ht, hp, he, Except.map, Bind.bind, Except.bind] <;> rfl

theorem extend_contract_data_ttl_v2_spec [DecidableEq ContractId] [DecidableEq Key]
    (ctx : Context ContractId Key) (state : State ContractId Key Value) (time : LedgerTime)
    (durability : Durability) (key : Key) (extendTo minExtension maxExtension : UInt32) :
    let slot := ctx.slot durability key
    extendContractDataTtlV2 ctx state time durability key extendTo minExtension maxExtension =
      if durability = .instance then
        .error .invalidAction
      else if maxExtension.toNat < minExtension.toNat then
        .error .invalidInput
      else
        match prepareTtl ctx state time slot extendTo with
        | .error error => .error error
        | .ok entry =>
          let delta := min (min (extendTo.toNat - entry.remaining time) maxExtension.toNat)
            (time.maxLiveUntil.toNat - entry.liveUntil.toNat)
          let deadline := entry.liveUntil.toNat + delta
          if delta < minExtension.toNat then .ok state
          else if 2^32 ≤ deadline then .error .contextInternalError
          else .ok (applyTtl state slot entry (UInt32.ofNat deadline)) := by
  by_cases hd : durability = .instance
  · simp [extendContractDataTtlV2, hd] <;> rfl
  · by_cases hl : maxExtension.toNat < minExtension.toNat
    · simp [extendContractDataTtlV2, hd, hl] <;> rfl
    · cases hp : prepareTtl ctx state time (ctx.slot durability key) extendTo <;>
        simp [extendContractDataTtlV2, hd, hl, hp] <;> rfl

theorem extend_contract_data_ttl_other_slot [DecidableEq ContractId] [DecidableEq Key]
    (ctx : Context ContractId Key) (state next : State ContractId Key Value) (time : LedgerTime)
    (durability : Durability) (key : Key) (threshold extendTo : UInt32)
    (h : extendContractDataTtl ctx state time durability key threshold extendTo = .ok next)
    (other : Slot ContractId Key) (hne : other ≠ ctx.slot durability key) :
    next other = state other := by
  rw [extend_contract_data_ttl_spec] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases hp : prepareTtl ctx state time (ctx.slot durability key) extendTo with
      | error error => simp [hp, Except.map] at h
      | ok entry =>
        simp only [hp, Except.map, Except.ok.injEq] at h
        split at h
        · subst next
          exact apply_ttl_other_slot _ _ _ _ _ hne
        · cases h
          rfl

theorem extend_contract_data_ttl_v2_other_slot [DecidableEq ContractId] [DecidableEq Key]
    (ctx : Context ContractId Key) (state next : State ContractId Key Value) (time : LedgerTime)
    (durability : Durability) (key : Key) (extendTo minExtension maxExtension : UInt32)
    (h : extendContractDataTtlV2 ctx state time durability key extendTo minExtension maxExtension =
      .ok next)
    (other : Slot ContractId Key) (hne : other ≠ ctx.slot durability key) :
    next other = state other := by
  rw [extend_contract_data_ttl_v2_spec] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · cases hp : prepareTtl ctx state time (ctx.slot durability key) extendTo with
      | error error => simp [hp] at h
      | ok entry =>
        simp only [hp] at h
        split at h
        · cases h
          rfl
        · split at h
          · contradiction
          · cases h
            exact apply_ttl_other_slot _ _ _ _ _ hne

theorem extend_contract_data_ttl_preserves_value [DecidableEq ContractId] [DecidableEq Key]
    (ctx : Context ContractId Key) (state next : State ContractId Key Value) (time : LedgerTime)
    (durability : Durability) (key : Key) (threshold extendTo : UInt32)
    (h : extendContractDataTtl ctx state time durability key threshold extendTo = .ok next) :
    ∀ slot, valueAt next slot = valueAt state slot := by
  intro slot
  by_cases same : slot = ctx.slot durability key
  · subst same
    rw [extend_contract_data_ttl_spec] at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · cases hp : prepareTtl ctx state time (ctx.slot durability key) extendTo with
        | error error => simp [hp, Except.map] at h
        | ok entry =>
          simp only [hp, Except.map, Except.ok.injEq] at h
          have hstored := prepare_ttl_entry ctx state time (ctx.slot durability key) extendTo entry hp
          split at h
          · subst next
            simp [valueAt, hstored,
              apply_ttl_at_slot state (ctx.slot durability key) entry
                (UInt32.ofNat (min (time.sequence.toNat + extendTo.toNat) time.maxLiveUntil.toNat))
                hstored]
          · cases h
            rfl
  · have hother := extend_contract_data_ttl_other_slot ctx state next time durability key
      threshold extendTo h slot same
    simp [valueAt, hother]

theorem extend_contract_data_ttl_v2_preserves_value [DecidableEq ContractId] [DecidableEq Key]
    (ctx : Context ContractId Key) (state next : State ContractId Key Value) (time : LedgerTime)
    (durability : Durability) (key : Key) (extendTo minExtension maxExtension : UInt32)
    (h : extendContractDataTtlV2 ctx state time durability key extendTo minExtension maxExtension =
      .ok next) :
    ∀ slot, valueAt next slot = valueAt state slot := by
  intro slot
  by_cases same : slot = ctx.slot durability key
  · subst same
    rw [extend_contract_data_ttl_v2_spec] at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · cases hp : prepareTtl ctx state time (ctx.slot durability key) extendTo with
        | error error => simp [hp] at h
        | ok entry =>
          simp only [hp] at h
          have hstored := prepare_ttl_entry ctx state time (ctx.slot durability key) extendTo entry hp
          split at h
          · cases h
            rfl
          · split at h
            · contradiction
            · cases h
              unfold valueAt applyTtl
              rw [hstored]
              split <;> simp [updateSlot, hstored]
  · have hother := extend_contract_data_ttl_v2_other_slot ctx state next time durability key
      extendTo minExtension maxExtension h slot same
    simp [valueAt, hother]

end SorobanLean.Host.Storage
