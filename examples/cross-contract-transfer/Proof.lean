import SorobanLean

/-! A cross-contract vault linked to a Stellar Asset Contract (SAC) over `LedgerState`.
Authorization (`SDK.Address.require_auth*`), SAC balance transfers (`Host.StellarAsset`),
persistent share storage (`SDK.Storage`), and atomic transaction rollback
(`LedgerState.runAtomic`) all operate on the single canonical `LedgerState.State`. -/

namespace CrossContractTransfer

open SorobanLean.Host
open SorobanLean.SDK

inductive Action where
  | deposit | withdraw

structure Vault where
  contractId : BitVec 256
  cap : Int
  sacCtx : LedgerState.Context

structure Request where
  action : Action
  owner : BitVec 256
  amount : Int

def sharesCodec : Storage.Codec (BitVec 256) RuntimeVal Int RuntimeVal HostError where
  encodeKey owner := .vector [.symbol "Shares".toUTF8, .address owner]
  encodeValue amount := .int128 .signed (BitVec.ofInt 128 amount)
  decodeValue
    | .int128 .signed raw => .ok raw.toInt
    | _ => .error HostError.unexpectedType

def readShares (ctx : LedgerState.StorageContext) (state : LedgerState.State)
    (owner : BitVec 256) : Except HostError Int := do
  match ← (Storage.get ctx state.store .persistent sharesCodec owner).mapError
      (fun | .host e => HostError.ofStorageError e | .conversion e => e) with
  | none => return 0
  | some amount => return amount

def writeShares (ctx : LedgerState.StorageContext) (state : LedgerState.State)
    (owner : BitVec 256) (amount : Int) : Except HostError LedgerState.State := do
  let store ← (Storage.set ctx state.store .persistent sharesCodec owner amount).mapError
    HostError.ofStorageError
  return { state with store }

def invoke (vault : Vault) (state : LedgerState.State) (request : Request) :
    Except HostError (Unit × LedgerState.State) :=
  if request.amount ≤ 0 then .error (.hostError 0 8)
  else do
    let authed ← Address.require_auth state request.owner (some vault.sacCtx)
    let shares ← readShares vault.sacCtx.storage authed request.owner
    match request.action with
    | .deposit =>
      let paid ← StellarAsset.transfer vault.sacCtx authed
        (.account request.owner) (.contract vault.contractId) none request.amount
      let (vaultBal, live) ← StellarAsset.rawBalance vault.sacCtx paid (.contract vault.contractId)
      if vault.cap < vaultBal then .error (.hostError 0 1)
      else
        let stored ← writeShares vault.sacCtx.storage live request.owner (shares + request.amount)
        return ((), stored)
    | .withdraw =>
      if shares < request.amount then .error (.hostError 0 2)
      else
        let paid ← StellarAsset.transfer vault.sacCtx authed
          (.contract vault.contractId) (.account request.owner) none request.amount
        let stored ← writeShares vault.sacCtx.storage paid request.owner (shares - request.amount)
        return ((), stored)

theorem deposit_commits_and_preserves_other_slots (vault : Vault) (state next : LedgerState.State)
    (owner : BitVec 256) (amount : Int)
    (ok : LedgerState.runAtomic (invoke vault) state ⟨.deposit, owner, amount⟩ = (.ok (), next))
    (other : Storage.Slot Auth.ContractId RuntimeVal)
    (nonTemp : other.durability ≠ .temporary)
    (notBalance : ∀ addr, other ≠ vault.sacCtx.storage.slot .persistent (SacContractBalance.key addr))
    (notOwnerShares : other ≠ vault.sacCtx.storage.slot .persistent (sharesCodec.encodeKey owner)) :
    next.store other = state.store other := by
  have hStep : invoke vault state ⟨.deposit, owner, amount⟩ = .ok ((), next) := by
    cases h : invoke vault state ⟨.deposit, owner, amount⟩ with
    | error => simp [LedgerState.runAtomic, Transaction.step, h] at ok
    | ok p =>
      cases p with | mk unitVal st =>
      simp only [LedgerState.runAtomic, Transaction.step, h, Prod.mk.injEq] at ok
      obtain ⟨_, rfl⟩ := ok
      cases unitVal; simp
  unfold invoke at hStep
  split at hStep
  · contradiction
  · obtain ⟨authed, hAuth, hStep⟩ := SacContractBalance.successfulBind hStep
    obtain ⟨shares, hRead, hStep⟩ := SacContractBalance.successfulBind hStep
    obtain ⟨paid, hPaid, hStep⟩ := SacContractBalance.successfulBind hStep
    obtain ⟨⟨vaultBal, live⟩, hBal, hStep⟩ := SacContractBalance.successfulBind hStep
    dsimp only at hStep
    split at hStep
    · contradiction
    · obtain ⟨stored, hWrite, hDone⟩ := SacContractBalance.successfulBind hStep
      cases hDone
      have hAuthSlot : authed.store other = state.store other :=
        Address.require_auth_preserves_non_nonce_slots hAuth other
          fun k hEq => nonTemp (hEq ▸ LedgerState.nonceSlot_durability k)
      have hPaidSlot : paid.store other = authed.store other :=
        StellarAsset.transfer_preserves_persistent_other_slots hPaid other nonTemp notBalance
      have hBalSlot : live.store other = paid.store other := by
        unfold StellarAsset.rawBalance at hBal
        obtain ⟨⟨_, _⟩, hRaw, hEq⟩ := SacContractBalance.map_eq_ok hBal
        cases hEq
        unfold SacContractBalance.balance at hRaw
        obtain ⟨rawOpt, _, hRaw⟩ := SacContractBalance.successfulBind hRaw
        rcases rawOpt with _ | _
        · cases hRaw; rfl
        · obtain ⟨_, _, hRaw⟩ := SacContractBalance.successfulBind hRaw
          obtain ⟨_, _, hRaw⟩ := SacContractBalance.successfulBind hRaw
          cases hRaw
          rename_i hExt
          exact Storage.extend_contract_data_ttl_other_slot _ _ _ _ _ _ _ _
            (SacContractBalance.mapError_eq_ok hExt) other (notBalance vault.contractId)
      have hWriteSlot : next.store other = live.store other := by
        unfold writeShares at hWrite
        obtain ⟨st, hSet, hDone⟩ := SacContractBalance.successfulBind hWrite
        cases hDone
        exact (Storage.put_contract_data_effect _ _ _ _ _ _
          (SacContractBalance.mapError_eq_ok hSet)).2.2 other notOwnerShares
      exact hWriteSlot.trans (hBalSlot.trans (hPaidSlot.trans hAuthSlot))

theorem rejection_rolls_back (vault : Vault) (state : LedgerState.State) (request : Request)
    (error : HostError) (rejected : invoke vault state request = .error error) :
    LedgerState.runAtomic (invoke vault) state request = (.error error, state) :=
  LedgerState.runAtomic_error rejected

theorem unauthorized_rolls_back (vault : Vault) (state : LedgerState.State) (request : Request)
    (positive : 0 < request.amount) (noSigned : state.signedAuthorization = none)
    (nonempty : state.auth.frames ≠ []) (denied : request.owner ≠ state.auth.source) :
    LedgerState.runAtomic (invoke vault) state request = (.error (.hostError 9 6), state) := by
  apply rejection_rolls_back
  have notLe : ¬ request.amount ≤ 0 := Int.not_le.mpr positive
  simp [invoke, notLe, Address.require_auth_wrong_source (some vault.sacCtx) noSigned nonempty denied,
    Bind.bind, Except.bind]

theorem cap_failure_rolls_back_token_success (vault : Vault) (state authed paid live : LedgerState.State)
    (owner : BitVec 256) (amount shares vaultBal : Int)
    (positive : 0 < amount)
    (authorized : Address.require_auth state owner (some vault.sacCtx) = .ok authed)
    (readOk : readShares vault.sacCtx.storage authed owner = .ok shares)
    (tokenSucceeded : StellarAsset.transfer vault.sacCtx authed
      (.account owner) (.contract vault.contractId) none amount = .ok paid)
    (balOk : StellarAsset.rawBalance vault.sacCtx paid (.contract vault.contractId) = .ok (vaultBal, live))
    (exceedsCap : vault.cap < vaultBal) :
    LedgerState.runAtomic (invoke vault) state ⟨.deposit, owner, amount⟩ =
      (.error (.hostError 0 1), state) := by
  apply rejection_rolls_back
  have notLe : ¬ amount ≤ 0 := Int.not_le.mpr positive
  simp [invoke, notLe, authorized, readOk, tokenSucceeded, balOk, exceedsCap,
    Bind.bind, Except.bind]

#assert_standard_axioms

end CrossContractTransfer
