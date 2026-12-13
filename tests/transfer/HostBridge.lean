import TransferProof
import SorobanLean.Host.TransferFrame

/-!
Connect the generated transfer method to the decoded ledger frame. Compare
the call result's success bit and all committed caller balances. An accepted
authorization and successful staging expose the nested invocation outcome.
A denied authorization needs no staging assumption.
-/
namespace TransferBridge

open SorobanLean.Host LedgerState Dispatch TransferFrame StrKey

def observe (granted accepted : Bool) : Transfer.Interpretation.Context :=
  ⟨fun _ => granted, fun _ _ _ => accepted⟩

def sameOutcome (ctx : Context) (s : State) (a b : Address) (n : UInt64)
    (registry : Registry) (hook : Auth.ContractId) (granted accepted : Bool) : Prop :=
  let before := balances ctx s
  let source := Transfer.Interpretation.discardValue
    (Transfer.Interpretation.Transfer.transfer () a b n (.contract hook))
    (observe granted accepted) before
  let host := TransferFrame.run ctx s a b n registry hook
  source.isOk = host.1.isOk ∧ Transfer.commit before source = balances ctx host.2

variable {ctx : Context} {s checked staged : State} {a b : Address} {n : UInt64}
  {registry : Registry} {hook : Auth.ContractId} {err : HostError}

theorem denied
    (failure : authorizeAddress ctx (pushAuthFrame (target ctx a b n hook) s) a .current =
      .error err) (r : Registry) (unused : Bool) :
    sameOutcome ctx s a b n r hook false unused := by
  simp only [sameOutcome, Transfer.Interpretation.extracted, observe, Transfer.unauthorized,
    TransferFrame.run, enter, action, AuthorizedCall.guarded, Action.bind,
    AuthorizedCall.requireAuth, failure, finish, exitResult]
  exact ⟨rfl, rfl⟩

theorem after_writes
    (authorized : authorizeAddress ctx (pushAuthFrame (target ctx a b n hook) s) a .current =
      .ok checked)
    (writes : stage ctx checked a b n = .ok staged)
    (separate : Separate registry ctx hook) :
    sameOutcome ctx s a b n registry hook true
      (requireUnit ((invoke registry ctx (checkTarget hook)).run staged).1).isOk := by
  have transferred := (stage_success writes).2
  rw [authorized_balances authorized] at transferred
  obtain ⟨_, _, x, y, pre, result⟩ := Transfer.execute_ok_iff.mp transferred
  simp only [sameOutcome, Transfer.Interpretation.extracted, observe, Transfer.execute, pre,
    TransferFrame.run, enter, action, AuthorizedCall.guarded, Action.bind,
    AuthorizedCall.requireAuth, authorized, body, writes]
  cases hc : (invoke registry ctx (checkTarget hook)).run staged with
  | mk r u =>
    cases hr : requireUnit r with
    | error =>
      simp only [finish, exitResult]
      exact ⟨rfl, rfl⟩
    | ok v =>
      have good : ∀ w, requireUnit w = .ok v → w = .ok .void ∧ v = .void := by
        intro w h
        cases w with
        | error => cases h
        | ok w => cases w <;> cases h; exact ⟨rfl, rfl⟩
      obtain ⟨rfl, rfl⟩ := good r hr
      exact ⟨rfl, (result.symm.trans (separate _ _ hc).symm)⟩

/-- For valid arithmetic, the live ledger has the requisite access and codecs.
The implication remains silent about invalid arithmetic and rejected credentials. -/
def Writable (ctx : Context) (s : State) (a b : Address) (n : UInt64)
    (hook : Auth.ContractId) : Prop :=
  ∀ t pair, authorizeAddress ctx (pushAuthFrame (target ctx a b n hook) s) a .current = .ok t →
    Transfer.next (balances ctx s) a b n = .ok pair → ∃ u, stage ctx t a b n = .ok u

/-- The entry is live in this ledger projection and either absent or typed u64. -/
def accessible (ctx : Context) (s : State) (a : Address) : Prop :=
  Storage.enforce ctx.storage (slot ctx a) .readWrite = .ok () ∧
  (Storage.valueAt s.store (slot ctx a) = none ∨
    ∃ bits, Storage.valueAt s.store (slot ctx a) = some (.u64 bits))

private theorem validated {k : Address}
    (auth : authorizeAddress ctx (pushAuthFrame (target ctx a b n hook) s) a .current =
      .ok checked)
    (ready : accessible ctx s k) : validate ctx checked k = .ok () := by
  have same := authorizeAddress_preserves_non_nonce_slots auth (slot ctx k)
    (fun _ h => Storage.Durability.noConfusion (congrArg Storage.Slot.durability h))
  have read := Storage.enforce_read_of_write _ _ ready.1
  change checked.store (slot ctx k) = s.store (slot ctx k) at same
  have readEq : Storage.valueAt checked.store (slot ctx k) = Storage.valueAt s.store (slot ctx k) :=
    by simp only [Storage.valueAt, same]
  rcases ready.2 with absent | ⟨_, present⟩ <;>
    simp [validate, *, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

private theorem put_ready (t : State) {k : Address} (v : UInt64)
    (ready : Storage.enforce ctx.storage (slot ctx k) .readWrite = .ok ()) :
    ∃ u, putContractData ctx t .persistent (key k) (.u64 v.toBitVec) = .ok u := by
  have valid : ContractTtl.validatePutContractData ctx.ttlContext t.contractTtl
      .persistent (key k) (.u64 v.toBitVec) = .ok () := by cases k <;> rfl
  unfold slot at ready
  simp [putContractData, ContractTtl.putContractDataVal, valid, Storage.put_contract_data_spec,
    ready, Except.mapError, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem writable (first : accessible ctx s a) (second : accessible ctx s b) :
    Writable ctx s a b n hook := by
  rintro t ⟨x, y⟩ auth computed
  have disjoint := (Transfer.next_ok_iff.mp computed).1
  obtain ⟨mid, debit⟩ := put_ready t x first.1
  obtain ⟨u, credit⟩ := put_ready mid y second.1
  refine ⟨u, ?_⟩
  simp [stage, disjoint, validated auth first, validated auth second, authorized_balances auth,
    computed, debit, credit, Except.mapError, Bind.bind, Except.bind]

/-- Derive the two abstract booleans from actual host authorization and nested
dispatch. The input to the hook includes both tentative balance writes. -/
def observations (ctx : Context) (s : State) (a b : Address) (n : UInt64)
    (registry : Registry) (hook : Auth.ContractId) : Bool × Bool :=
  match authorizeAddress ctx (pushAuthFrame (target ctx a b n hook) s) a .current with
  | .error _ => (false, false)
  | .ok t =>
    match stage ctx t a b n with
    | .error _ => (true, false)
    | .ok u => (true, (requireUnit ((invoke registry ctx (checkTarget hook)).run u).1).isOk)

theorem corresponds (access : Writable ctx s a b n hook)
    (separate : Separate registry ctx hook) :
    let obs := observations ctx s a b n registry hook
    sameOutcome ctx s a b n registry hook obs.1 obs.2 := by
  cases ha : authorizeAddress ctx (pushAuthFrame (target ctx a b n hook) s) a .current with
  | error =>
    simp only [observations, ha]
    exact denied ha _ _
  | ok t =>
    cases hs : stage ctx t a b n with
    | ok u =>
      simp only [observations, ha, hs]
      exact after_writes ha hs separate
    | error =>
      cases hp : Transfer.next (balances ctx s) a b n with
      | ok pair =>
        obtain ⟨_, hu⟩ := access _ _ ha hp
        rw [hs] at hu
        contradiction
      | error =>
        simp only [observations, ha, hs, sameOutcome, Transfer.Interpretation.extracted,
          observe, Transfer.execute, hp, TransferFrame.run, enter, action, AuthorizedCall.guarded,
          Action.bind, AuthorizedCall.requireAuth, body, finish, exitResult]
        exact ⟨rfl, rfl⟩

theorem counter_corresponds (first : accessible ctx s a) (second : accessible ctx s b)
    (code : ContractTtl.Hash) (count : UInt32) (allow : Bool) :
    let r := counterRegistry code count allow
    let obs := observations ctx s a b n r hook
    sameOutcome ctx s a b n r hook obs.1 obs.2 :=
  corresponds (writable first second) (counter_separate code count allow ctx hook)

end TransferBridge
#audit_local_soroban_theorem TransferBridge.denied
#audit_local_soroban_theorem TransferBridge.after_writes
#audit_local_soroban_theorem TransferBridge.corresponds
#audit_local_soroban_theorem TransferBridge.counter_corresponds
#emit_soroban_theorem_type TransferBridge.corresponds
#emit_soroban_theorem_type TransferBridge.counter_corresponds
#assert_module_standard_axioms
