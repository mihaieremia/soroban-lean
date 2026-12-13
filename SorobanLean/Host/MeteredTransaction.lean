import SorobanLean.Host.TransactionHistory
import SorobanLean.Host.Budget
import SorobanLean.Host.Meter

/-!
Decoded transactions with explicit ordinary budget charges and releases.
Each metered action must prove both the dispatch frame condition and
agreement with replay of the recorded operations. A charge error stops
the trace at the offending request. Transactions start with individual
budgets supplied by the caller. Nested actions share a budget.

The caller supplies the ordered charge sites and the schedule. Completeness
of those sites against the production host, native Rust execution, shadow
meters and diagnostic costs require separate correspondence proofs.
-/
namespace SorobanLean.Host.MeteredTransaction

open LedgerState TransactionHistory
variable {α β ρ : Type}

inductive Op where
  | debit (r : Budget.Request)
  | release (amount : UInt64)

def Op.apply (b : Budget.State) : Op → Budget.Outcome
  | .debit r => Budget.charge b r
  | .release n => (.ok (), b.refund n)

def replay (b : Budget.State) : List Op → Budget.Outcome
  | [] => (.ok (), b)
  | op :: xs => match op.apply b with
    | (.ok (), c) => replay c xs
    | (.error e, c) => (.error e, c)

theorem replay_append {b c : Budget.State} {xs : List Op}
    (h : replay b xs = (.ok (), c)) (ys : List Op) :
    replay b (xs ++ ys) = replay c ys := by
  induction xs generalizing b with
  | nil => simp [replay] at h; rw [h, List.nil_append]
  | cons op xs ih =>
    simp only [List.cons_append, replay] at h ⊢
    cases he : op.apply b with
    | mk r d =>
      rw [he] at h
      cases r with
      | error => cases h
      | ok => exact ih h

/-- The accounting dimensions that cannot decrease, including on failure.
A release can reduce memory.net but cannot decrease the recorded peak. -/
structure Retained (b c : Budget.State) : Prop where
  cpuLimit : c.cpu.limit = b.cpu.limit
  memoryLimit : c.memory.limit = b.memory.limit
  cpu : b.cpu.net ≤ c.cpu.net
  cpuPeak : b.cpu.peak ≤ c.cpu.peak
  memoryPeak : b.memory.peak ≤ c.memory.peak

theorem Retained.refl (b : Budget.State) : Retained b b :=
  ⟨rfl, rfl, UInt64.le_refl _, UInt64.le_refl _, UInt64.le_refl _⟩

theorem Retained.trans {a b c : Budget.State} (h : Retained a b) (k : Retained b c) :
    Retained a c :=
  ⟨k.cpuLimit.trans h.cpuLimit, k.memoryLimit.trans h.memoryLimit,
    UInt64.le_trans h.cpu k.cpu, UInt64.le_trans h.cpuPeak k.cpuPeak, UInt64.le_trans h.memoryPeak k.memoryPeak⟩

theorem op_retained (b : Budget.State) (op : Op) : Retained b (op.apply b).2 := by
  cases op with
  | release => exact ⟨rfl, rfl, UInt64.le_refl _, UInt64.le_refl _, UInt64.le_refl _⟩
  | debit r =>
    simp only [Op.apply, Budget.charge]
    split
    · exact Retained.refl _
    · split
      · exact ⟨rfl, rfl, Budget.net_monotone _ _, (Budget.peak_bounds _ _).1, UInt64.le_refl _⟩
      · split <;>
          exact ⟨rfl, rfl, Budget.net_monotone _ _, (Budget.peak_bounds _ _).1,
            (Budget.peak_bounds _ _).1⟩

theorem replay_retained (b : Budget.State) (xs : List Op) : Retained b (replay b xs).2 := by
  induction xs generalizing b with
  | nil => exact Retained.refl _
  | cons op xs ih =>
    rw [replay]
    have h := op_retained b op
    cases he : op.apply b with
    | mk r d =>
      rw [he] at h
      cases r with
      | error => exact h
      | ok => exact h.trans (ih d)

structure Result (α : Type) where
  outcome : Except HostError α
  ledger : State
  budget : Budget.State
  trace : List Op

/-- Either all budget operations succeeded, or execution stopped at the
final debit. The latter case excludes fabricated trailing trace entries. -/
def Accounted (b : Budget.State) (r : Result α) : Prop :=
  replay b r.trace = (.ok (), r.budget) ∨
    ∃ xs c req e, r.trace = xs ++ [.debit req] ∧ replay b xs = (.ok (), c) ∧
      Budget.charge c req = (.error e, r.budget) ∧ r.outcome = .error e

theorem Accounted.exact_budget {b : Budget.State} {r : Result α} (h : Accounted b r) :
    (replay b r.trace).2 = r.budget := by
  rcases h with ok | ⟨xs, c, req, e, tr, hs, hc, _⟩
  · rw [ok]
  · rw [tr, replay_append hs, replay, Op.apply, hc]

theorem Accounted.retained {b : Budget.State} {r : Result α} (h : Accounted b r) :
    Retained b r.budget := by
  simpa only [h.exact_budget] using replay_retained b r.trace

theorem Accounted.success {b : Budget.State} {r : Result α} (h : Accounted b r)
    {x : α} (ok : r.outcome = .ok x) : replay b r.trace = (.ok (), r.budget) := by
  rcases h with done | ⟨_, _, _, _, _, _, _, he⟩
  · exact done
  · rw [ok] at he; cases he

structure Action (α : Type) where
  run : State → Budget.State → Result α
  effects : ∀ s b, Dispatch.Effects s (run s b).ledger
  accounting : ∀ s b, Accounted b (run s b)

namespace Action

def lift (a : Dispatch.Action α) : Action α where
  run s b := ⟨(a.run s).1, (a.run s).2, b, []⟩
  effects s _ := a.effects s
  accounting _ _ := .inl rfl

def charge (req : Budget.Request) : Action Unit where
  run s b := ⟨(Budget.charge b req).1, s, (Budget.charge b req).2, [.debit req]⟩
  effects s _ := Dispatch.Effects.refl s
  accounting s b := by
    simp only [Accounted, replay, Op.apply]
    cases h : Budget.charge b req with
    | mk r c =>
      cases r with
      | ok => exact .inl rfl
      | error e => exact .inr ⟨[], b, req, e, rfl, rfl, h, rfl⟩

def release (amount : UInt64) : Action Unit where
  run s b := ⟨.ok (), s, b.refund amount, [.release amount]⟩
  effects s _ := Dispatch.Effects.refl s
  accounting _ _ := .inl rfl

def continueWith (r : Result α) (f : α → Action β) : Result β :=
  match r.outcome with
  | .error e => ⟨.error e, r.ledger, r.budget, r.trace⟩
  | .ok x =>
    let t := (f x).run r.ledger r.budget
    {t with trace := r.trace ++ t.trace}

theorem continue_accounted {b : Budget.State} {r : Result α} (h : Accounted b r)
    (f : α → Action β) : Accounted b (continueWith r f) := by
  unfold continueWith
  cases he : r.outcome with
  | error e =>
    rcases h with ok | ⟨xs, c, req, err, tr, hs, hc, outcome⟩
    · exact .inl ok
    · cases he.symm.trans outcome
      exact .inr ⟨xs, c, req, e, tr, hs, hc, rfl⟩
  | ok x =>
    have first := h.success he
    rcases (f x).accounting r.ledger r.budget with ok | ⟨xs, c, req, err, tr, hs, hc, outcome⟩
    · exact .inl ((replay_append first _).trans ok)
    · refine .inr ⟨r.trace ++ xs, c, req, err, ?_, (replay_append first _).trans hs, hc, outcome⟩
      simp only [tr, List.append_assoc]

def bind (a : Action α) (f : α → Action β) : Action β where
  run s b := continueWith (a.run s b) f
  accounting s b := continue_accounted (a.accounting s b) f
  effects s b := by
    unfold continueWith
    split
    · exact a.effects s b
    · exact (a.effects s b).trans ((f _).effects _ _)

instance : Monad Action where
  pure x := lift (.ret x)
  bind := bind

end Action

/-- Forget the trace while retaining execution at the given initial budget.
This lets the ordinary ledger rollback laws apply to a metered action. -/
def Action.project (a : Action α) (b : Budget.State) : Dispatch.Action α where
  run s := ⟨(a.run s b).outcome, (a.run s b).ledger⟩
  effects s := a.effects s b

def execute (a : Action α) (s : State) (b : Budget.State) : Result α :=
  let r := a.run s b
  {r with ledger := match r.outcome with
    | .error _ => rollbackChild s r.ledger
    | .ok _ => r.ledger}

theorem projection (a : Action α) (s : State) (b : Budget.State) :
    runTx (a.project b).toLedger s =
      ((execute a s b).outcome, (execute a s b).ledger) := by
  simp only [runTx, Dispatch.Action.toLedger, ExceptT.run, Action.project, execute]
  cases (a.run s b).outcome <;> rfl

theorem accounted (a : Action α) (s : State) (b : Budget.State) :
    Accounted b (execute a s b) := a.accounting s b

theorem FailedExecutionPreservesCommittedState {a : Action α} {s : State} {b : Budget.State}
    {e : HostError} (failed : (execute a s b).outcome = .error e) :
    Rollback s (execute a s b).ledger ∧
    observe (execute a s b).ledger = observe s ∧
    (execute a s b).budget = (a.run s b).budget ∧
    Retained b (execute a s b).budget := by
  have h := projection a s b
  rw [failed] at h
  have rb := TransactionLaws.failure h
  exact ⟨rb, observe_rollback rb, rfl, (accounted a s b).retained⟩

theorem SuccessfulExecutionPreservesInvariant {a : Action α} {s : State} {b : Budget.State}
    {value : α} (P : Committed → Prop) (initial : P (observe s))
    (commit : ∀ t, (a.project b).run s = (.ok value, t) → P (observe s) → P (observe t))
    (success : (execute a s b).outcome = .ok value) :
    P (observe (execute a s b).ledger) ∧
    replay b (execute a s b).trace = (.ok (), (execute a s b).budget) := by
  have h := projection a s b
  rw [success] at h
  exact ⟨commit _ (TransactionLaws.success h) initial, (accounted a s b).success success⟩

/-- A debit after a tentative write can fail. The final ledger then uses
the original savepoint, the continuation is skipped, and all prior resource
operations plus the single failed debit are retained in order. -/
theorem late_charge_failure {a : Action α} {s : State} {b next : Budget.State}
    {x : α} {e : HostError} {req : Budget.Request}
    (first : (a.run s b).outcome = .ok x)
    (over : Budget.charge (a.run s b).budget req = (.error e, next))
    (k : α → Action β) :
    let program := a >>= fun y => Action.charge req >>= fun _ => k y
    execute program s b =
      ⟨.error e, rollbackChild s (a.run s b).ledger, next,
         (a.run s b).trace ++ [.debit req]⟩ ∧
    observe (execute program s b).ledger = observe s ∧
    e.recoveryCode = none := by
  intro program
  have eq : execute program s b =
      ⟨.error e, rollbackChild s (a.run s b).ledger, next,
         (a.run s b).trace ++ [.debit req]⟩ := by
    simp only [program, execute, Bind.bind, Action.bind, Action.continueWith, Action.charge,
      first, over]
  have err : (execute program s b).outcome = .error e := by rw [eq]
  exact ⟨eq, (FailedExecutionPreservesCommittedState err).2.1, Budget.failure_nonrecoverable over⟩

structure Receipt (ρ α : Type) where
  request : ρ
  initial : Budget.State
  outcome : Except HostError α
  budget : Budget.State
  trace : List Op

def Receipt.checked (r : Receipt ρ α) : Prop :=
  (replay r.initial r.trace).2 = r.budget ∧ Retained r.initial r.budget ∧
  ∀ e c, replay r.initial r.trace = (.error e, c) →
    r.outcome = .error e ∧ e.recoveryCode = none

def receipt (req : ρ) (b : Budget.State) (r : Result α) : Receipt ρ α :=
  ⟨req, b, r.outcome, r.budget, r.trace⟩

theorem receipt_checked (req : ρ) {b : Budget.State} {r : Result α} (h : Accounted b r) :
    (receipt req b r).checked := by
  refine ⟨h.exact_budget, h.retained, ?_⟩
  intro e c failure
  simp only [receipt] at failure ⊢
  rcases h with ok | ⟨xs, mid, debit, err, tr, hs, hc, outcome⟩
  · rw [ok] at failure; cases failure
  · rw [tr, replay_append hs, replay, Op.apply, hc] at failure
    cases failure
    exact ⟨outcome, Budget.failure_nonrecoverable hc⟩

def history (body : ρ → Action α) : State → List (ρ × Budget.State) → List (Receipt ρ α) × State
  | s, [] => ([], s)
  | s, (request, b) :: xs =>
    let r := execute (body request) s b
    let tail := history body r.ledger xs
    (receipt request b r :: tail.1, tail.2)

theorem history_projection (body : ρ → Action α) (s : State) (xs : List (ρ × Budget.State)) :
    TransactionHistory.run (fun p : ρ × Budget.State => (body p.1).project p.2) s xs =
      ((history body s xs).1.map (fun r => ((r.request, r.initial), r.outcome)),
       (history body s xs).2) := by
  induction xs generalizing s with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨req, b⟩ := p
    simp only [TransactionHistory.run, history, projection, ih, List.map_cons, receipt]

/-- Every input has exactly one receipt, including failed transactions. -/
theorem history_receipts (body : ρ → Action α) (s : State) (xs : List (ρ × Budget.State)) :
    (history body s xs).1.map (fun r => (r.request, r.initial)) = xs ∧
    ∀ r ∈ (history body s xs).1, r.checked := by
  induction xs generalizing s with
  | nil => simp [history]
  | cons p xs ih =>
    obtain ⟨req, b⟩ := p
    obtain ⟨order, sound⟩ := ih (execute (body req) s b).ledger
    simp only [history, List.map_cons, order, List.mem_cons]
    refine ⟨rfl, ?_⟩
    rintro r (rfl | mem)
    · exact receipt_checked _ (accounted _ _ _)
    · exact sound _ mem

theorem CommittedHistoryPreservesInvariant (body : ρ → Action α) (P : Committed → Prop)
    (commit : ∀ s req b value t, P (observe s) →
      ((body req).project b).run s = (.ok value, t) → P (observe t))
    (s : State) (initial : P (observe s)) (xs : List (ρ × Budget.State)) :
    P (observe (history body s xs).2) ∧ ∀ r ∈ (history body s xs).1, r.checked := by
  have preserved := TransactionHistory.run_preserves
    (fun p : ρ × Budget.State => (body p.1).project p.2) P
    (fun t p => commit t p.1 p.2) s initial xs
  rw [history_projection] at preserved
  exact ⟨preserved, (history_receipts body s xs).2⟩

/-- Integrate the existing metered import traces. A rejected debit never
evaluates the continuation and records only the attempted prefix. -/
def Action.charges : List Budget.Request → Action Unit
  | [] => pure ()
  | r :: rs => charge r >>= fun _ => charges rs

theorem charges_run (rs : List Budget.Request) (s : State) (b : Budget.State) :
    let r := (Action.charges rs).run s b
    r.ledger = s ∧ (r.outcome, r.budget) = Budget.run b rs := by
  induction rs generalizing b with
  | nil => exact ⟨rfl, rfl⟩
  | cons req rs ih =>
    simp only [Action.charges, Bind.bind, Action.bind, Action.continueWith, Action.charge,
      Budget.run]
    cases Budget.charge b req with
    | mk r next =>
      cases r with
      | error => exact ⟨rfl, rfl⟩
      | ok => exact ih next

def Action.meter (call : Meter.Call α) (rates : Meter.Schedule) (fuel : UInt64) : Action α :=
  charges (call.trace rates fuel) >>= fun _ => pure (call.eval ())

theorem meter_agrees (call : Meter.Call α) (rates : Meter.Schedule) (fuel : UInt64)
    (s : State) (b : Budget.State) :
    let r := (Action.meter call rates fuel).run s b
    r.ledger = s ∧ (r.outcome, r.budget) = call.invoke rates fuel b := by
  obtain ⟨ledger, ran⟩ := charges_run (call.trace rates fuel) s b
  simp only [Action.meter, Bind.bind, Action.bind, Action.continueWith, Meter.Call.invoke,
    ← ran, ledger]
  cases ((Action.charges (call.trace rates fuel)).run s b).outcome <;> exact ⟨rfl, rfl⟩

/-- A resolved child starts with the caller's current budget. The caller
must establish preflight, including reentry and installed handler resolution.
The same frame handles ordinary returns and returned ScError values. -/
def Action.enter (target : Dispatch.Target) (child : Action RuntimeVal) : Action RuntimeVal where
  run s b :=
    let r := child.run (pushAuthFrame target s) b
    let pair := Dispatch.finish s r.ledger (Dispatch.exitResult r.outcome)
    {r with outcome := pair.1, ledger := pair.2}
  effects s b := Dispatch.enter_effects s target (child.project b)
  accounting s b := by
    rcases child.accounting (pushAuthFrame target s) b with ok |
      ⟨xs, c, req, e, tr, hs, hc, err⟩
    · exact .inl ok
    · refine .inr ⟨xs, c, req, e, tr, hs, hc, ?_⟩
      simp only [err, Dispatch.exitResult, Dispatch.finish]

theorem NestedExecutionRespectsFrameConditions (target : Dispatch.Target)
    (child : Action RuntimeVal) (s : State) (b : Budget.State) :
    let r := (Action.enter target child).run s b
    (r.outcome, r.ledger) = Dispatch.enter s target (child.project b) ∧
    r.budget = (child.run (pushAuthFrame target s) b).budget ∧
    r.trace = (child.run (pushAuthFrame target s) b).trace ∧
    Dispatch.Effects s r.ledger ∧ Retained b r.budget ∧
    (∀ e, r.outcome = .error e → Rollback s r.ledger) := by
  refine ⟨rfl, rfl, rfl, (Action.enter target child).effects s b,
    ((Action.enter target child).accounting s b).retained, ?_⟩
  intro err failed
  obtain ⟨tail, he⟩ := (child.effects (pushAuthFrame target s) b).log
  simp only [Action.enter, Dispatch.finish] at failed ⊢
  split at failed
  · cases failed
  · exact rollback_of_append s _ tail he

/-- Recovery is attempted after rollback. A nonrecoverable host budget
error remains a failure and therefore short-circuits the next bind. -/
def Action.tryEnter (target : Dispatch.Target) (child : Action RuntimeVal) : Action RuntimeVal where
  run s b :=
    let r := (enter target child).run s b
    {r with outcome := Dispatch.recover r.outcome}
  effects := (enter target child).effects
  accounting s b := by
    rcases (enter target child).accounting s b with ok |
      ⟨xs, c, req, e, tr, hs, hc, err⟩
    · exact .inl ok
    · refine .inr ⟨xs, c, req, e, tr, hs, hc, ?_⟩
      simp only [err, Dispatch.recover, Budget.failure_nonrecoverable hc]

theorem nested_debit_failure (target : Dispatch.Target) (child : Action RuntimeVal)
    (s : State) (b c : Budget.State) (e : HostError)
    (failed : replay b (child.run (pushAuthFrame target s) b).trace = (.error e, c)) :
    let r := (Action.tryEnter target child).run s b
    r.outcome = .error e ∧ r.budget = c ∧ Rollback s r.ledger := by
  have check := receipt_checked target ((Action.enter target child).accounting s b)
  have he := check.2.2 e c failed
  change ((Action.enter target child).run s b).outcome = .error e ∧ e.recoveryCode = none at he
  refine ⟨?_, ?_, (NestedExecutionRespectsFrameConditions target child s b).2.2.2.2.2 e he.1⟩
  · simp only [Action.tryEnter, he.1, Dispatch.recover, he.2]
  · have eq := (child.accounting (pushAuthFrame target s) b).exact_budget
    rw [failed] at eq
    exact eq.symm

end SorobanLean.Host.MeteredTransaction
#assert_module_standard_axioms
