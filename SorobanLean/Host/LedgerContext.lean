import Std

namespace SorobanLean.Host.LedgerContext

abbrev NetworkId := Vector UInt8 32

/-- The fields of the native ledger metadata read by the ledger context imports. -/
structure Info where
  protocolVersion : BitVec 32
  sequence : BitVec 32
  timestamp : BitVec 64
  networkId : NetworkId
  maxEntryTtl : BitVec 32

/-- The address of the contract in the current frame. -/
structure ContractAddress where
  contractId : BitVec 256
  deriving DecidableEq, Repr

/-- Semantic errors of the context getters before guest encoding and budget charges. -/
inductive Error where
  | internalError
  deriving DecidableEq, Repr

def getLedgerVersion (info : Option Info) : Except Error (BitVec 32) :=
  match info with
  | some ledger => .ok ledger.protocolVersion
  | none => .error .internalError

def getLedgerSequence (info : Option Info) : Except Error (BitVec 32) :=
  match info with
  | some ledger => .ok ledger.sequence
  | none => .error .internalError

def getLedgerTimestamp (info : Option Info) : Except Error (BitVec 64) :=
  match info with
  | some ledger => .ok ledger.timestamp
  | none => .error .internalError

def getLedgerNetworkId (info : Option Info) : Except Error ByteArray :=
  match info with
  | some ledger => .ok ⟨ledger.networkId.toArray⟩
  | none => .error .internalError

def getCurrentContractAddress (currentContractId : Option (BitVec 256)) :
    Except Error ContractAddress :=
  match currentContractId with
  | some contractId => .ok ⟨contractId⟩
  | none => .error .internalError

/-- The TTL includes the current ledger. Addition uses the native checked U32 bound. -/
def checkedLiveUntilLedger (sequence ttl : BitVec 32) : Option (BitVec 32) :=
  let deadline := sequence.toNat + (ttl.toNat - 1)
  if deadline < 2^32 then some (BitVec.ofNat 32 deadline) else none

def getMaxLiveUntilLedger (info : Option Info) : Except Error (BitVec 32) :=
  match info with
  | some ledger =>
    match checkedLiveUntilLedger ledger.sequence ledger.maxEntryTtl with
    | some deadline => .ok deadline
    | none => .error .internalError
  | none => .error .internalError

theorem ledger_version (info : Info) : getLedgerVersion (some info) = .ok info.protocolVersion :=
  rfl

theorem ledger_sequence (info : Info) : getLedgerSequence (some info) = .ok info.sequence :=
  rfl

theorem ledger_timestamp (info : Info) : getLedgerTimestamp (some info) = .ok info.timestamp :=
  rfl

theorem ledger_network_id (info : Info) :
    getLedgerNetworkId (some info) = .ok ⟨info.networkId.toArray⟩ :=
  rfl

theorem ledger_network_id_size (info : Info) (bytes : ByteArray)
    (result : getLedgerNetworkId (some info) = .ok bytes) :
    bytes.size = 32 := by
  cases result
  exact info.networkId.size_toArray

theorem current_contract_address (id : BitVec 256) :
    getCurrentContractAddress (some id) = .ok ⟨id⟩ :=
  rfl

theorem current_contract_address_absent :
    getCurrentContractAddress none = .error .internalError :=
  rfl

theorem missing_ledger_info :
    getLedgerVersion none = .error .internalError ∧
    getLedgerSequence none = .error .internalError ∧
    getLedgerTimestamp none = .error .internalError ∧
    getLedgerNetworkId none = .error .internalError ∧
    getMaxLiveUntilLedger none = .error .internalError :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem checked_live_until_ledger_ok_iff (sequence ttl deadline : BitVec 32) :
    checkedLiveUntilLedger sequence ttl = some deadline ↔
      deadline.toNat = sequence.toNat + (ttl.toNat - 1) := by
  by_cases fits : sequence.toNat + (ttl.toNat - 1) < 2^32
  · simp only [checkedLiveUntilLedger, ite_eq_left fits, Option.some.injEq]
    constructor
    · intro equal
      rw [← equal, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
    · intro equal
      exact BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits, equal])
  · simp only [checkedLiveUntilLedger, ite_eq_right fits, reduceCtorEq, false_iff]
    intro equal
    exact fits (equal ▸ deadline.isLt)

theorem checked_live_until_ledger_none_iff (sequence ttl : BitVec 32) :
    checkedLiveUntilLedger sequence ttl = none ↔ 2^32 ≤ sequence.toNat + (ttl.toNat - 1) := by
  by_cases fits : sequence.toNat + (ttl.toNat - 1) < 2^32
  · simp [checkedLiveUntilLedger, fits, Nat.not_le_of_lt fits]
  · simp [checkedLiveUntilLedger, fits, Nat.le_of_not_gt fits]

theorem max_live_until_ledger_ok_iff (info : Info) (deadline : BitVec 32) :
    getMaxLiveUntilLedger (some info) = .ok deadline ↔
      deadline.toNat = info.sequence.toNat + (info.maxEntryTtl.toNat - 1) := by
  rw [← checked_live_until_ledger_ok_iff]
  unfold getMaxLiveUntilLedger
  cases result : checkedLiveUntilLedger info.sequence info.maxEntryTtl <;> simp [result]

theorem max_live_until_ledger_overflow_iff (info : Info) :
    getMaxLiveUntilLedger (some info) = .error .internalError ↔
      2^32 ≤ info.sequence.toNat + (info.maxEntryTtl.toNat - 1) := by
  rw [← checked_live_until_ledger_none_iff]
  unfold getMaxLiveUntilLedger
  cases result : checkedLiveUntilLedger info.sequence info.maxEntryTtl <;> simp [result]

theorem max_live_until_ledger_small_ttl (info : Info) (short : info.maxEntryTtl.toNat ≤ 1) :
    getMaxLiveUntilLedger (some info) = .ok info.sequence := by
  apply (max_live_until_ledger_ok_iff _ _).mpr
  omega

theorem max_live_until_ledger_at_least_current (info : Info) (deadline : BitVec 32)
    (result : getMaxLiveUntilLedger (some info) = .ok deadline) :
    info.sequence.toNat ≤ deadline.toNat := by
  rw [(max_live_until_ledger_ok_iff _ _).mp result]
  exact Nat.le_add_right _ _

end SorobanLean.Host.LedgerContext
