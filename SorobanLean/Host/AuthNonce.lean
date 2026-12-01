import SorobanLean.Host.ContractId
import SorobanLean.Host.GuestStorage

namespace SorobanLean.Host.AuthNonce

open SorobanLean.Wasm (Trap)

structure Key where
  address : StrKey.Address
  nonce : BitVec 64
  deriving DecidableEq

abbrev Context := Storage.Context Unit Key
abbrev State := Storage.State Unit Key Unit

def invalidExpiration : Trap := .hostError 9 2
def existingNonce : Trap := .hostError 9 4

/-- Nonces use the host's temporary ledger namespace. The input storage is an
    enforcing view containing entries restored or visible at the current ledger. -/
def consume (ctx : Context) (time : Storage.LedgerTime) (state : State)
    (key : Key) (expiration : UInt32) : Except Trap State :=
  if time.sequence ≤ expiration ∧ expiration ≤ time.maxLiveUntil then do
    let slot := ctx.slot .temporary key
    let present ← (Storage.hasContractData ctx state .temporary key).mapError GuestStorage.errorTrap
    if present then .error existingNonce
    else
      (Storage.enforce ctx slot .readWrite).mapError GuestStorage.errorTrap
      return Storage.updateSlot state slot (some ⟨(), some (max expiration ctx.temporaryMinLiveUntil)⟩)
  else .error invalidExpiration

theorem consume_success_entry {ctx time state key expiration after}
    (ran : consume ctx time state key expiration = .ok after) :
    state (ctx.slot .temporary key) = none ∧
      after = Storage.updateSlot state (ctx.slot .temporary key)
        (some ⟨(), some (max expiration ctx.temporaryMinLiveUntil)⟩) := by
  unfold consume at ran
  split at ran
  · cases allowed : Storage.enforce ctx (ctx.slot .temporary key) .readOnly with
    | error failure => simp [Storage.hasContractData, allowed, Bind.bind, Except.bind, Except.mapError] at ran
    | ok granted =>
      cases stored : state (ctx.slot .temporary key) with
      | some entry =>
        simp [Storage.hasContractData, allowed, Storage.valueAt, stored, Bind.bind, Except.bind,
          Except.mapError, Pure.pure, Except.pure] at ran
      | none =>
        cases visible : Storage.enforce ctx (ctx.slot .temporary key) .readWrite with
        | error failure =>
          simp [Storage.hasContractData, allowed, Storage.valueAt, stored, visible, Bind.bind, Except.bind,
            Except.mapError, Pure.pure, Except.pure] at ran
        | ok permitted =>
          simp [Storage.hasContractData, allowed, Storage.valueAt, stored, visible, Bind.bind, Except.bind,
            Except.mapError, Pure.pure, Except.pure] at ran
          exact ⟨rfl, ran.symm⟩
  · cases ran

theorem consume_preserves_present {ctx time state key expiration after slot entry}
    (ran : consume ctx time state key expiration = .ok after)
    (present : state slot = some entry) : after slot = some entry := by
  obtain ⟨fresh, rfl⟩ := consume_success_entry ran
  have other : slot ≠ ctx.slot .temporary key := by
    rintro rfl
    rw [fresh] at present
    cases present
  simpa only [Storage.update_slot_other _ _ _ _ other] using present

theorem consume_expired (ctx : Context) (time : Storage.LedgerTime) (state : State)
    (key : Key) (expiration : UInt32) (expired : expiration < time.sequence) :
    consume ctx time state key expiration = .error invalidExpiration := by
  have outside : ¬ time.sequence ≤ expiration := UInt32.not_le.mpr expired
  simp [consume, outside]

theorem consume_expiration_too_late (ctx : Context) (time : Storage.LedgerTime) (state : State)
    (key : Key) (expiration : UInt32) (late : time.maxLiveUntil < expiration) :
    consume ctx time state key expiration = .error invalidExpiration := by
  have outside : ¬ expiration ≤ time.maxLiveUntil := UInt32.not_le.mpr late
  simp [consume, outside]

theorem consume_fresh (ctx : Context) (time : Storage.LedgerTime) (state : State)
    (key : Key) (expiration : UInt32)
    (current : time.sequence ≤ expiration) (within : expiration ≤ time.maxLiveUntil)
    (absent : state (ctx.slot .temporary key) = none)
    (writable : Storage.enforce ctx (ctx.slot .temporary key) .readWrite = .ok ()) :
    consume ctx time state key expiration = .ok
      (Storage.updateSlot state (ctx.slot .temporary key)
        (some ⟨(), some (max expiration ctx.temporaryMinLiveUntil)⟩)) := by
  have readable := Storage.enforce_read_of_write _ _ writable
  simp [consume, current, within, Storage.hasContractData,
    Storage.valueAt, readable, absent, writable, Bind.bind, Except.bind,
    Except.mapError, Pure.pure, Except.pure]

theorem consume_replay (ctx : Context) (time : Storage.LedgerTime) (state : State)
    (key : Key) (expiration liveUntil : UInt32)
    (current : time.sequence ≤ expiration) (within : expiration ≤ time.maxLiveUntil)
    (present : state (ctx.slot .temporary key) = some ⟨(), some liveUntil⟩)
    (readable : Storage.enforce ctx (ctx.slot .temporary key) .readOnly = .ok ()) :
    consume ctx time state key expiration = .error existingNonce := by
  simp [consume, current, within, Storage.hasContractData,
    Storage.valueAt, readable, present, Bind.bind, Except.bind, Except.mapError,
    Pure.pure, Except.pure]

end SorobanLean.Host.AuthNonce
