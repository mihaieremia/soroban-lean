import SorobanLean.SDK.WriteSequence

/-! Ordered transactions on a fixed restored ledger. Only successful mutations
of the queried key change the predicted read. Failure does not stop the caller
from submitting another transaction. -/
namespace SorobanLean.SDK.TypedStorage.KeyedHistory
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK.Invocation

variable {K V A : Type} (c : Cell K V)

structure Edit (K V : Type) where
  key : K
  value : Option V

def applyEdit (x : Edit K V) : Action Unit :=
  let cell := { c with key := x.key }
  match x.value with
  | none => cell.remove
  | some v => cell.set v

abbrev Outcome := Except HostError Unit

def predict (x : Edit K V) (r : Outcome) (old : Except HostError (Option V)) :=
  match r with
  | .error _ => old
  | .ok _ => if c.kc.encode c.key = c.kc.encode x.key then .ok x.value else old

theorem step (x : Edit K V) {s t : State} {r : Outcome}
    (h : runTx (applyEdit c x) s = (r, t)) :
    c.read t = predict c x r (c.read s) := by
  cases r with
  | error e => exact read_after_failure c h
  | ok u =>
    cases u
    obtain ⟨k, value⟩ := x
    unfold predict
    simp only
    split
    · rename_i eq
      have same : c.key = k := c.kc.injective eq
      subst k
      cases value with
      | none => exact c.remove_readback (commit_run h)
      | some v => exact c.set_readback (commit_run h)
    · rename_i ne
      have different : c.slot ≠ ({c with key := k} : Cell K V).slot :=
        fun eq => ne (congrArg Storage.Slot.key eq)
      cases value with
      | none => exact Cell.remove_frame _ c different (commit_run h)
      | some v => exact Cell.set_frame _ c different (commit_run h)

def execute (action : A → Action Unit) : List A → State → List Outcome × State
  | [], s => ([], s)
  | a :: xs, s =>
    let (r, t) := runTx (action a) s
    let (rs, u) := execute action xs t
    (r :: rs, u)

theorem history (action : A → Action Unit) (edit : A → Edit K V)
    (bound : ∀ a, action a = applyEdit c (edit a)) (xs : List A) (s : State) :
    let (rs, t) := execute action xs s
    rs.length = xs.length ∧
    c.read t = (xs.zip rs).foldl (fun old ar => predict c (edit ar.1) ar.2 old) (c.read s) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl, rfl⟩
  | cons a xs ih =>
    generalize h : runTx (action a) s = p; obtain ⟨r, t⟩ := p
    generalize rest : execute action xs t = q; obtain ⟨rs, u⟩ := q
    have tail := ih t
    simp only [execute, h, rest, List.length_cons, List.zip_cons_cons, List.foldl_cons] at tail ⊢
    rw [bound] at h
    exact ⟨congrArg Nat.succ tail.1, tail.2.trans (by rw [step c _ h])⟩

end SorobanLean.SDK.TypedStorage.KeyedHistory
#assert_module_standard_axioms
