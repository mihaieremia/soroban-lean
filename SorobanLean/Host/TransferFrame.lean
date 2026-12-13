import SorobanLean.Host.Transfer
import SorobanLean.Host.AuthorizedCall

/-!
Run the checked address transfer inside a decoded host frame. The sender
authorizes the current call. A nested check executes after both writes.
Failure propagates across both frames. Successful callbacks must preserve
the caller's balance projection, a separate registry obligation.
The registry-to-Wasm link, metering and exact trap codes remain open.
-/
namespace SorobanLean.Host.TransferFrame

open LedgerState Dispatch StrKey

def key : Address → RuntimeVal
  | .account id => .address id
  | .contract id => .contractAddress id

theorem key_injective {a b : Address} (eq : key a = key b) : a = b := by
  cases a <;> cases b <;> simp_all [key]

def slot (ctx : Context) (a : Address) := ctx.storage.slot .persistent (key a)

def balances (ctx : Context) (s : State) : Transfer.Balances :=
  fun a => match Storage.valueAt s.store (slot ctx a) with
    | some (.u64 v) => some ⟨v⟩
    | _ => none

/-- Missing values are allowed. A present entry of the wrong type aborts. -/
def validate (ctx : Context) (s : State) (a : Address) : Except HostError Unit := do
  let _ ← (Storage.enforce ctx.storage (slot ctx a) .readOnly).mapError HostError.ofStorageError
  match Storage.valueAt s.store (slot ctx a) with
  | none | some (.u64 _) => return ()
  | _ => throw .unsupportedValue

def stage (ctx : Context) (s : State) (a b : Address) (n : UInt64) : Except HostError State := do
  if a = b then throw (.hostError 1 6)
  validate ctx s a
  validate ctx s b
  let pair ← (Transfer.next (balances ctx s) a b n).mapError (fun _ => HostError.hostError 1 6)
  let t ← putContractData ctx s .persistent (key a) (.u64 pair.1.toBitVec)
  putContractData ctx t .persistent (key b) (.u64 pair.2.toBitVec)

theorem write_balance {ctx : Context} {s t : State} {a : Address} {v : UInt64}
    (h : putContractData ctx s .persistent (key a) (.u64 v.toBitVec) = .ok t) :
    Effects s t ∧ ∀ k, balances ctx t k = if k = a then some v else balances ctx s k := by
  obtain ⟨store, raw, eq⟩ := successfulBind h
  cases eq
  obtain ⟨_, _, put⟩ := successfulBind (mapError_eq_ok raw)
  obtain ⟨same, _, frame⟩ := Storage.put_contract_data_effect _ _ _ _ _ _ (mapError_eq_ok put)
  refine ⟨⟨rfl, [], by simp⟩, ?_⟩
  intro k
  by_cases hk : k = a
  · subst k
    simp [balances, slot, same]
  · have ne : slot ctx k ≠ slot ctx a := fun e => hk (key_injective (congrArg Storage.Slot.key e))
    simp [balances, hk, Storage.valueAt, frame _ ne]

theorem stage_success {ctx : Context} {s t : State} {a b : Address} {n : UInt64}
    (h : stage ctx s a b n = .ok t) :
    Effects s t ∧ Transfer.transfer (balances ctx s) a b n true true = .ok (balances ctx t) := by
  unfold stage at h
  split at h
  · cases h
  obtain ⟨_, _, h⟩ := successfulBind h
  obtain ⟨_, _, h⟩ := successfulBind h
  obtain ⟨⟨x, y⟩, pair, h⟩ := successfulBind h
  obtain ⟨mid, first, second⟩ := successfulBind h
  obtain ⟨e₁, w₁⟩ := write_balance first
  obtain ⟨e₂, w₂⟩ := write_balance second
  refine ⟨e₁.trans e₂, Transfer.execute_ok_iff.mpr ⟨rfl, rfl, x, y, mapError_eq_ok pair, ?_⟩⟩
  funext k
  rw [w₂, w₁]
  rfl

def checkTarget (hook : Auth.ContractId) : Target := ⟨hook, "check", []⟩

def requireUnit : Except HostError RuntimeVal → Except HostError RuntimeVal
  | .error e => .error e
  | .ok .void => .ok .void
  | .ok _ => .error .unsupportedValue

def body (ctx : Context) (a b : Address) (n : UInt64) (registry : Registry)
    (hook : Auth.ContractId) : Action RuntimeVal where
  run s := match stage ctx s a b n with
    | .error e => (.error e, s)
    | .ok t =>
      let child := (invoke registry ctx (checkTarget hook)).run t
      (requireUnit child.1, child.2)
  effects s := by
    cases h : stage ctx s a b n with
    | error => exact Effects.refl _
    | ok t =>
      have effect := (stage_success h).1.trans ((invoke registry ctx (checkTarget hook)).effects t)
      exact effect

def action (ctx : Context) (a b : Address) (n : UInt64) (registry : Registry)
    (hook : Auth.ContractId) : Action RuntimeVal :=
  AuthorizedCall.guarded ctx a .current (body ctx a b n registry hook)

def target (ctx : Context) (a b : Address) (n : UInt64) (hook : Auth.ContractId) : Target :=
  ⟨ctx.contractId, "transfer", [key a, key b, .u64 n.toBitVec, .contractAddress hook]⟩

/-- Start after the outer target was resolved. Nested calls still use full public dispatch. -/
def run (ctx : Context) (s : State) (a b : Address) (n : UInt64) (registry : Registry)
    (hook : Auth.ContractId) :=
  enter s (target ctx a b n hook) (action ctx a b n registry hook)

variable {ctx : Context} {s checked staged final : State} {a b : Address} {n : UInt64}
  {registry : Registry} {hook : Auth.ContractId} {err : HostError}

theorem denied
    (failed : authorizeAddress ctx (pushAuthFrame (target ctx a b n hook) s) a .current =
      .error err) (r : Registry) :
    (run ctx s a b n r hook).1 = .error err ∧ Rollback s (run ctx s a b n r hook).2 := by
  simp only [run, enter, action, AuthorizedCall.guarded, Action.bind,
    AuthorizedCall.requireAuth, failed, finish, exitResult]
  exact ⟨True.intro, rollback_of_append s _ [] (by simp [pushAuthFrame])⟩

/-- A hook rejection restores the outer savepoint, including both prior writes. -/
theorem nested_failure
    (authorized : authorizeAddress ctx (pushAuthFrame (target ctx a b n hook) s) a .current =
      .ok checked)
    (writes : stage ctx checked a b n = .ok staged)
    (failure : (invoke registry ctx (checkTarget hook)).run staged = (.error err, final)) :
    run ctx s a b n registry hook = (.error err, rollbackChild s final) ∧
      Rollback s (run ctx s a b n registry hook).2 := by
  simp only [run, enter, action, AuthorizedCall.guarded, Action.bind,
    AuthorizedCall.requireAuth, authorized, body, writes, failure, requireUnit, finish, exitResult]
  have e := (action ctx a b n registry hook).effects (pushAuthFrame (target ctx a b n hook) s)
  simp only [action, AuthorizedCall.guarded, Action.bind, AuthorizedCall.requireAuth,
    authorized, body, writes, failure] at e
  obtain ⟨tail, h⟩ := e.log
  exact ⟨True.intro, rollback_of_append s _ tail h⟩

theorem authorized_balances
    (authorized : authorizeAddress ctx (pushAuthFrame (target ctx a b n hook) s) a .current =
      .ok checked) :
    balances ctx checked = balances ctx s := by
  funext k
  have eq := authorizeAddress_preserves_non_nonce_slots authorized (slot ctx k)
    (fun _ heq => Storage.Durability.noConfusion (congrArg Storage.Slot.durability heq))
  simp only [balances, Storage.valueAt, eq]
  rfl

/-- Successful execution refines the pure transfer on the caller's balances.
The condition on the callback allows it to update its own storage. -/
theorem commit
    (authorized : authorizeAddress ctx (pushAuthFrame (target ctx a b n hook) s) a .current =
      .ok checked)
    (writes : stage ctx checked a b n = .ok staged)
    (success : (invoke registry ctx (checkTarget hook)).run staged = (.ok .void, final))
    (separate : balances ctx final = balances ctx staged) :
    run ctx s a b n registry hook = (.ok .void, popAuthFrame final) ∧
    Transfer.transfer (balances ctx s) a b n true true =
      .ok (balances ctx (run ctx s a b n registry hook).2) := by
  simp only [run, enter, action, AuthorizedCall.guarded, Action.bind,
    AuthorizedCall.requireAuth, authorized, body, writes, success, requireUnit, finish, exitResult]
  refine ⟨True.intro, ?_⟩
  change Transfer.transfer _ _ _ _ _ _ = .ok (balances ctx final)
  rw [separate, ← authorized_balances authorized]
  exact (stage_success writes).2

/-- A handler that returns normally leaves the caller's persistent address slots alone. -/
def Separate (registry : Registry) (ctx : Context) (hook : Auth.ContractId) : Prop :=
  ∀ t u, (invoke registry ctx (checkTarget hook)).run t = (.ok .void, u) →
    balances ctx u = balances ctx t

/-- Start with just a successful host result and a frame condition for the hook.
Recover the transfer theorem, including successful sender authorization. -/
theorem success {after : State} {value : RuntimeVal}
    (ok : run ctx s a b n registry hook = (.ok value, after))
    (separate : Separate registry ctx hook) :
    value = .void ∧
    (∃ t, authorizeAddress ctx (pushAuthFrame (target ctx a b n hook) s) a .current = .ok t) ∧
    Transfer.transfer (balances ctx s) a b n true true = .ok (balances ctx after) := by
  obtain ⟨t, auth, returned, popped⟩ :=
    (AuthorizedCall.enter_success_iff ctx a .current s after (target ctx a b n hook)
      (body ctx a b n registry hook) value).mp ok
  change authorizeAddress ctx (pushAuthFrame (target ctx a b n hook) s) a .current = .ok t at auth
  cases hs : stage ctx t a b n with
  | error => simp [body, hs, exitResult] at returned
  | ok staged =>
    cases hc : (invoke registry ctx (checkTarget hook)).run staged with
    | mk r u =>
      cases r with
      | error => simp [body, hs, hc, requireUnit, exitResult] at returned
      | ok v =>
        have unitReturn : ∀ w, exitResult (requireUnit (.ok w)) = .ok value →
            w = RuntimeVal.void ∧ value = .void := by
          intro w
          cases w <;> simp [requireUnit, exitResult, eq_comm]
        simp only [body, hs, hc] at returned
        obtain ⟨rfl, rfl⟩ := unitReturn v returned
        have result := (commit auth hs hc (separate _ _ hc)).2
        rw [ok] at result
        exact ⟨rfl, ⟨t, auth⟩, result⟩

theorem conservation {after : State} {value : RuntimeVal}
    (ok : run ctx s a b n registry hook = (.ok value, after))
    (separate : Separate registry ctx hook) :
    let before := balances ctx s
    let updated := balances ctx after
    (Transfer.balance updated a).toNat + (Transfer.balance updated b).toNat =
      (Transfer.balance before a).toNat + (Transfer.balance before b).toNat ∧
    ∀ k, k ≠ a → k ≠ b → updated k = before k := by
  have proof := (success ok separate).2.2
  exact ⟨Transfer.conservation proof, fun _ ha hb => Transfer.frame proof ha hb⟩

/-- All failures after entering the outer frame restore its savepoint,
including a failed second write or a malformed hook return. -/
theorem failure {after : State}
    (failed : run ctx s a b n registry hook = (.error err, after)) :
    Rollback s after := by
  let before := pushAuthFrame (target ctx a b n hook) s
  obtain ⟨tail, h⟩ := ((action ctx a b n registry hook).effects before).log
  simp only [run, enter, finish] at failed
  split at failed
  · cases failed
  · cases failed
    exact rollback_of_append s _ tail h

/-- A decoded callback that writes a symbol-keyed counter before deciding
whether to reject. The caller supplies the next counter and acceptance bit. -/
def counterBody (ctx : Context) (count : UInt32) (allow : Bool) : Action RuntimeVal :=
  (Action.put ctx .persistent (.symbol "count".toUTF8) (.u32 count.toBitVec)).bind fun _ =>
    if allow then Action.ret .void else Action.fail (.contractError 19)

def counterRegistry (code : ContractTtl.Hash) (count : UInt32) (allow : Bool) : Registry :=
  fun exe name => if exe = .wasm code ∧ name = "check" then
    some fun c _ => counterBody c count allow
  else none

private theorem counter_put {c : Context} {v : UInt32}
    (h : putContractData c s .persistent (.symbol "count".toUTF8) (.u32 v.toBitVec) =
      .ok final) (caller : Context) :
    balances caller final = balances caller s := by
  obtain ⟨store, raw, eq⟩ := successfulBind h
  cases eq
  obtain ⟨_, _, put⟩ := successfulBind (mapError_eq_ok raw)
  obtain ⟨_, _, frame⟩ := Storage.put_contract_data_effect _ _ _ _ _ _ (mapError_eq_ok put)
  funext k
  have ne : slot caller k ≠ c.storage.slot .persistent (.symbol "count".toUTF8) := by
    intro he
    cases k <;> cases congrArg Storage.Slot.key he
  simp [balances, Storage.valueAt, frame _ ne]

/-- Discharge the callback frame condition for any resolved counter hook.
The counter key is disjoint from both account and contract address keys. -/
theorem counter_separate (code : ContractTtl.Hash) (count : UInt32) (allow : Bool)
    (caller : Context) (id : Auth.ContractId) :
    Separate (counterRegistry code count allow) caller id := by
  intro t u successful
  have resolved : ∀ act, prepare (counterRegistry code count allow) caller t (checkTarget id) =
      .ok act → act = counterBody (caller.forContract id) count allow := by
    intro act h
    obtain ⟨_, _, h⟩ := successfulBind h
    generalize ((checkTarget id).function.toList.take 2 == ['_', '_']) = flag at h
    cases flag
    case true => cases h
    obtain ⟨_, _, h⟩ := successfulBind h
    obtain ⟨exe, _, h⟩ := successfulBind h
    by_cases same : exe = .wasm code <;>
      simp [checkTarget, counterRegistry, same, Pure.pure, Except.pure] at h
    exact h.symm
  simp only [invoke] at successful
  cases p : prepare (counterRegistry code count allow) caller t (checkTarget id) with
  | error => simp [p] at successful
  | ok act =>
    have eq := resolved act p
    simp only [p, eq, enter, counterBody, Action.bind, Action.put] at successful
    cases hw : putContractData (caller.forContract id) (pushAuthFrame (checkTarget id) t)
        .persistent (.symbol "count".toUTF8) (.u32 count.toBitVec) with
    | error =>
      simp only [hw, exitResult, finish] at successful
      cases successful
    | ok after =>
      cases allow <;> simp only [hw, ite_true, Bool.false_eq_true, ite_false, Action.ret,
        Action.fail, exitResult, finish] at successful
      · cases successful
      cases successful
      exact counter_put hw caller

/-- For the counter registry, conservation holds across every call outcome.
The finite observation may include unrelated keys and may count each transfer
endpoint more than once, provided their multiplicities agree. -/
theorem counter_total (code : ContractTtl.Hash) (count : UInt32) (allow : Bool)
    (ctx : Context) (s : State) (a b : Address) (n : UInt64) (hook : Auth.ContractId)
    (keys : List Address) (paired : keys.count a = keys.count b) :
    Transfer.total (balances ctx (run ctx s a b n (counterRegistry code count allow) hook).2) keys =
      Transfer.total (balances ctx s) keys := by
  cases h : run ctx s a b n (counterRegistry code count allow) hook with
  | mk result after =>
    cases result with
    | error err =>
      have unchanged := (failure h).store
      have eq : balances ctx after = balances ctx s := by funext k; simp only [balances, unchanged]
      simp only [eq]
    | ok value =>
      have delta := Transfer.total_delta
        (success h (counter_separate code count allow ctx hook)).2.2 keys
      rw [paired] at delta
      exact Nat.add_right_cancel delta

end SorobanLean.Host.TransferFrame
#assert_module_standard_axioms
