import SorobanLean.Host.Transaction

/-! A one-to-one vault linked to a token with an exact balance-transfer specification.
Host authorization and the atomic transaction boundary enter as explicit dependencies. -/

namespace CrossContractTransfer

open SorobanLean.Host

abbrev Account := Nat
abbrev TokenId := Nat
abbrev Balances := TokenId → Account → Nat
abbrev Shares := Account → Nat

inductive Error where
  | unauthorized | selfTransfer | insufficientAssets | insufficientShares | capExceeded
  deriving DecidableEq

structure Transfer where
  token : TokenId
  sender : Account
  recipient : Account
  amount : Nat

def transferred (balances : Balances) (transfer : Transfer) : Balances :=
  fun token account =>
    if token = transfer.token then
      if account = transfer.sender then balances token account - transfer.amount
      else if account = transfer.recipient then balances token account + transfer.amount
      else balances token account
    else balances token account

abbrev Call := Balances → Transfer → Except Error Balances

def exactTransfer (balances : Balances) (transfer : Transfer) : Except Error Balances :=
  if transfer.sender = transfer.recipient then .error .selfTransfer
  else if balances transfer.token transfer.sender < transfer.amount then .error .insufficientAssets
  else .ok (transferred balances transfer)

def ImplementsExactTransfer (call : Call) : Prop :=
  ∀ balances transfer, call balances transfer = exactTransfer balances transfer

structure Vault where
  token : TokenId
  account : Account
  cap : Nat

structure State where
  balances : Balances
  shares : Shares

inductive Action where
  | deposit | withdraw

structure Request where
  action : Action
  owner : Account
  amount : Nat

/-- The host's authorization decision covers the owner and the exact vault request.
The linked token call is assumed to be invoked with the vault's authority for payouts. -/
abbrev Authorize := Vault → Request → Bool

def updatedShares (shares : Shares) (owner : Account) (amount : Nat) : Shares :=
  fun account => if account = owner then amount else shares account

def depositTransfer (vault : Vault) (owner : Account) (amount : Nat) : Transfer :=
  ⟨vault.token, owner, vault.account, amount⟩

def withdrawTransfer (vault : Vault) (owner : Account) (amount : Nat) : Transfer :=
  ⟨vault.token, vault.account, owner, amount⟩

def invoke (call : Call) (authorize : Authorize) (vault : Vault) (state : State)
    (request : Request) : Except Error (Unit × State) := do
  if !authorize vault request then throw .unauthorized
  let owner := request.owner
  let amount := request.amount
  match request.action with
  | .deposit =>
    let balances ← call state.balances (depositTransfer vault owner amount)
    if vault.cap < balances vault.token vault.account then throw .capExceeded
    return ((), ⟨balances, updatedShares state.shares owner (state.shares owner + amount)⟩)
  | .withdraw =>
    if state.shares owner < amount then throw .insufficientShares
    let balances ← call state.balances (withdrawTransfer vault owner amount)
    return ((), ⟨balances, updatedShares state.shares owner (state.shares owner - amount)⟩)

theorem transferred_deltas (balances : Balances) (transfer : Transfer)
    (distinct : transfer.sender ≠ transfer.recipient) :
    transferred balances transfer transfer.token transfer.sender =
        balances transfer.token transfer.sender - transfer.amount ∧
    transferred balances transfer transfer.token transfer.recipient =
        balances transfer.token transfer.recipient + transfer.amount ∧
    (∀ token account,
      token ≠ transfer.token ∨ (account ≠ transfer.sender ∧ account ≠ transfer.recipient) →
      transferred balances transfer token account = balances token account) := by
  refine ⟨by simp [transferred], by simp [transferred, Ne.symm distinct], ?_⟩
  intro token account unaffected
  rcases unaffected with otherToken | ⟨otherSender, otherRecipient⟩
  · simp [transferred, otherToken]
  · simp [transferred, otherSender, otherRecipient]

theorem updatedShares_deltas (shares : Shares) (owner : Account) (amount : Nat) :
    updatedShares shares owner amount owner = amount ∧
    (∀ account, account ≠ owner → updatedShares shares owner amount account = shares account) := by
  refine ⟨by simp [updatedShares], ?_⟩
  intro account different
  simp [updatedShares, different]

theorem deposit_commits (call : Call) (linked : ImplementsExactTransfer call)
    (authorize : Authorize) (vault : Vault) (state : State) (owner : Account) (amount : Nat)
    (authorized : authorize vault ⟨.deposit, owner, amount⟩ = true)
    (distinct : owner ≠ vault.account)
    (funded : amount ≤ state.balances vault.token owner)
    (withinCap : state.balances vault.token vault.account + amount ≤ vault.cap) :
    Transaction.step (invoke call authorize vault) state ⟨.deposit, owner, amount⟩ =
      (.ok (), ⟨transferred state.balances (depositTransfer vault owner amount),
        updatedShares state.shares owner (state.shares owner + amount)⟩) := by
  apply Transaction.step_ok
  simp [invoke, authorized, linked _ _, exactTransfer, depositTransfer, transferred, distinct,
    Ne.symm distinct, Nat.not_lt.mpr funded, Nat.not_lt.mpr withinCap, Bind.bind, Except.bind,
    Pure.pure, Except.pure]

theorem withdraw_commits (call : Call) (linked : ImplementsExactTransfer call)
    (authorize : Authorize) (vault : Vault) (state : State) (owner : Account) (amount : Nat)
    (authorized : authorize vault ⟨.withdraw, owner, amount⟩ = true)
    (distinct : vault.account ≠ owner)
    (shares : amount ≤ state.shares owner)
    (funded : amount ≤ state.balances vault.token vault.account) :
    Transaction.step (invoke call authorize vault) state ⟨.withdraw, owner, amount⟩ =
      (.ok (), ⟨transferred state.balances (withdrawTransfer vault owner amount),
        updatedShares state.shares owner (state.shares owner - amount)⟩) := by
  apply Transaction.step_ok
  simp [invoke, authorized, linked _ _, exactTransfer, withdrawTransfer, distinct,
    Nat.not_lt.mpr shares, Nat.not_lt.mpr funded, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem rejection_rolls_back (call : Call) (authorize : Authorize) (vault : Vault)
    (state : State) (request : Request) (error : Error)
    (rejected : invoke call authorize vault state request = .error error) :
    Transaction.step (invoke call authorize vault) state request = (.error error, state) :=
  Transaction.step_error _ _ _ _ rejected

theorem unauthorized_rolls_back (call : Call) (authorize : Authorize) (vault : Vault)
    (state : State) (request : Request) (denied : authorize vault request = false) :
    Transaction.step (invoke call authorize vault) state request = (.error .unauthorized, state) := by
  apply rejection_rolls_back
  simp [invoke, denied, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

theorem cap_failure_rolls_back_token_success (call : Call) (authorize : Authorize) (vault : Vault)
    (state : State) (owner : Account) (amount : Nat) (moved : Balances)
    (authorized : authorize vault ⟨.deposit, owner, amount⟩ = true)
    (tokenSucceeded : call state.balances (depositTransfer vault owner amount) = .ok moved)
    (exceedsCap : vault.cap < moved vault.token vault.account) :
    Transaction.step (invoke call authorize vault) state ⟨.deposit, owner, amount⟩ =
      (.error .capExceeded, state) := by
  apply rejection_rolls_back
  simp [invoke, authorized, tokenSucceeded, exceedsCap, Bind.bind, Except.bind, throw, throwThe, MonadExceptOf.throw]

end CrossContractTransfer
