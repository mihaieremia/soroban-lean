import SorobanLean.Host.TransactionLaws

/-!
Histories of decoded host actions. Each request runs in a separate
`LedgerState.runTx`. The next request receives its actual output state,
including any events marked failed and changes to ephemeral authorization.
A request can carry its own context. No ledger advancement is implicit.

`run_relates` lifts a one-call proof to a reference model driven by successful
request/result pairs. Only the reference model skips failures. The host sees
every request. A source application must supply the actual action and prove
the one-call property for that action.
-/
namespace SorobanLean.Host.TransactionHistory

open LedgerState

variable {α β σ : Type}

abbrev Receipt (α β : Type) := α × Except HostError β

def run (body : α → Dispatch.Action β) :
    State → List α → List (Receipt α β) × State
  | s, [] => ([], s)
  | s, req :: rest =>
    let (result, t) := runTx (body req).toLedger s
    let (tail, u) := run body t rest
    ((req, result) :: tail, u)

theorem requests (body : α → Dispatch.Action β) (s : State) (xs : List α) :
    (run body s xs).1.map Prod.fst = xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons req rest ih => simp only [run, List.map_cons, ih]

theorem run_append (body : α → Dispatch.Action β) (s : State) (xs ys : List α) :
    run body s (xs ++ ys) =
      let (left, t) := run body s xs
      let (right, u) := run body t ys
      (left ++ right, u) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons req rest ih => simp only [List.cons_append, run, ih]

/-- Independently accumulate a reference state from committed results. -/
def accumulate (step : σ → α → β → σ) (m : σ) (r : Receipt α β) : σ :=
  match r.2 with
  | .error _ => m
  | .ok value => step m r.1 value

theorem run_relates (body : α → Dispatch.Action β) (step : σ → α → β → σ)
    (rel : σ → State → Prop)
    (commit : ∀ m s req value t, rel m s → (body req).run s = (.ok value, t) →
      rel (step m req value) t)
    (rollback : ∀ m s t, rel m s → Rollback s t → rel m t)
    (m : σ) (s : State) (initial : rel m s) (xs : List α) :
    rel ((run body s xs).1.foldl (accumulate step) m) (run body s xs).2 := by
  induction xs generalizing s m with
  | nil => exact initial
  | cons req rest ih =>
    simp only [run]
    cases h : runTx (body req).toLedger s with
    | mk r t =>
      cases r with
      | error e =>
        exact ih m t (rollback m s t initial (TransactionLaws.failure h))
      | ok v =>
        exact ih (step m req v) t (commit m s req v t initial (TransactionLaws.success h))

/-- All four observations are restored even when the failed action
appended events or wrote tentative ledger entries. -/
structure Committed where
  store : Store
  ttl : ContractTtl.State
  classic : SacClassic.State
  events : List Events.ContractEvent

def observe (s : State) : Committed :=
  ⟨s.store, s.contractTtl, s.classic, Events.Buffer.contractEvents s.events⟩

theorem observe_rollback {s t : State} (h : Rollback s t) : observe t = observe s := by
  simp only [observe, h.store, h.contractTtl, h.classic, h.committed]

/-- A proof about committed data needs only a successful-execution lemma. -/
theorem run_preserves (body : α → Dispatch.Action β) (P : Committed → Prop)
    (commit : ∀ s req value t, P (observe s) → (body req).run s = (.ok value, t) →
      P (observe t))
    (s : State) (initial : P (observe s)) (xs : List α) :
    P (observe (run body s xs).2) := by
  exact run_relates body (fun (_ : Unit) _ _ => ()) (fun _ s => P (observe s))
    (fun _ => commit) (fun _ _ _ hp h => (observe_rollback h).symm ▸ hp) () s initial xs

theorem run_preserves_store (body : α → Dispatch.Action β) (P : Store → Prop)
    (commit : ∀ s req value t, P s.store → (body req).run s = (.ok value, t) →
      P t.store)
    (s : State) (initial : P s.store) (xs : List α) :
    P (run body s xs).2.store :=
  run_preserves body (fun c => P c.store) commit s initial xs

theorem run_frame (body : α → Dispatch.Action β) (slot : Storage.Slot Auth.ContractId RuntimeVal)
    (frame : ∀ s req value t, (body req).run s = (.ok value, t) →
      t.store slot = s.store slot)
    (s : State) (xs : List α) :
    (run body s xs).2.store slot = s.store slot :=
  run_preserves_store body (fun store => store slot = s.store slot)
    (fun a req v b prev h => (frame a req v b h).trans prev) s rfl xs

/-- Use compositional frame proofs from TransactionLaws to preserve the
SDK-visible cell and its lifetime through all prefixes. Executable
references need a separate argument about the TTL ledger. -/
theorem visible_frame (body : α → Dispatch.Action β) (slot : TransactionLaws.Slot)
    (ordinary : refOfSlot slot = none)
    (frame : ∀ req, TransactionLaws.Frames slot (body req))
    (s : State) (xs : List α) :
    let t := (run body s xs).2
    projectStorage t.contractTtl t.store slot = projectStorage s.contractTtl s.store slot := by
  simp only [projectStorage, ordinary]
  exact run_frame body slot (fun _ req _ _ h => frame req h) s xs

/-- An observation such as a persistent counter, token total or reserve
tracks exactly the signed changes from committed calls, in request order. -/
theorem run_accounts (body : α → Dispatch.Action β) (read : Committed → Int)
    (delta : α → β → Int)
    (commit : ∀ s req value t, (body req).run s = (.ok value, t) →
      read (observe t) = read (observe s) + delta req value)
    (s : State) (xs : List α) :
    read (observe (run body s xs).2) = (run body s xs).1.foldl
      (accumulate (fun total req value => total + delta req value)) (read (observe s)) :=
  run_relates body (fun total req value => total + delta req value)
    (fun m a => read (observe a) = m)
    (fun m a req v b prev h => by rw [commit a req v b h, prev])
    (fun m a b prev h => by rw [observe_rollback h, prev])
    _ s rfl xs

end SorobanLean.Host.TransactionHistory
#assert_module_standard_axioms
