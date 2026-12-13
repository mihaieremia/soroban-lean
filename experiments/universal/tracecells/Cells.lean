import Installed

namespace SorobanUniversal.Sequence.TraceCells
open TraceFlow LiveSchedule
variable {H S T E A : Type}

/-- The two RefCells are distinct fields of HostImpl. A hook's identity
    is retained, independently of whether it is called. -/
structure Cells (H : Type) where
  disableFlag : BitVec 64
  disabled : Bool
  hookFlag : BitVec 64
  hook : Option H

def observe (flag : BitVec 64) (value : Bool) : Read :=
  if 0 < (flag + 1).toInt then (if value then .yes else .no) else .busy

def acquire (flag : BitVec 64) : BitVec 64 :=
  if 0 < (flag + 1).toInt then flag + 1 else flag

def event (c : Cells H) : Event → Cells H
  | .readDisable => {c with disableFlag := acquire c.disableFlag}
  | .releaseDisable => {c with disableFlag := c.disableFlag - 1}
  | .readHook => {c with hookFlag := acquire c.hookFlag}
  | .releaseHook => {c with hookFlag := c.hookFlag - 1}
  | .dropHookError => c

def first (c : Cells H) := observe c.disableFlag c.disabled
def second (c : Cells H) := observe c.hookFlag c.hook.isSome

theorem borrow (f : BitVec 64) (b : Bool) :
    (observe f b = .busy ∧ acquire f = f ∧ ¬LedgerBorrow.available f) ∨
    (observe f b ≠ .busy ∧ 0 < (acquire f).toInt ∧
      (acquire f).toInt - 1 = f.toInt ∧ acquire f - 1 = f) := by
  by_cases ok : LedgerBorrow.available f
  · have safe := LedgerBorrow.release_safe f ok
    right
    cases b <;> simp only [acquire, observe, safe.1, ite_true, safe.2.1, BitVec.add_sub_cancel] <;> decide
  · left
    simp only [acquire, observe, LedgerBorrow.wrapping_test, ok, ite_false, not_false_eq_true, and_self]

theorem acquire_eq (f : BitVec 64) :
    acquire f = if LedgerBorrow.available f then f + 1 else f := by
  unfold acquire
  simp only [LedgerBorrow.wrapping_test]

theorem restored (c : Cells H) : (events (first c) (second c)).foldl event c = c := by
  cases c with
  | mk d b h v =>
    by_cases hd : LedgerBorrow.available d <;> by_cases hh : LedgerBorrow.available h <;>
      cases b <;> cases v <;>
      simp only [first, second, events, observe, LedgerBorrow.wrapping_test, hd, hh, ite_true, ite_false] <;>
      simp [event, acquire_eq, hd, hh]

abbrev Host (H S : Type) := World (Cells H × S)
def fields (s : Host H S) := s.rest.2.1
def put (s : Host H S) (c : Cells H) : Host H S := {s with rest := (s.rest.1, c, s.rest.2.2)}
def update (s : Host H S) (e : Event) : Host H S := put s (event (fields s) e)

theorem fold (s : Host H S) (es : List Event) :
    es.foldl update s = put s (es.foldl event (fields s)) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, List.foldl_cons, ih]
    rfl

def site (callback : A → Step (Host H S) E Unit) : Traced.Site (Host H S) E A where
  disable s := first (fields s)
  hook s := second (fields s)
  event := update
  call := callback

theorem run (callback : A → Step (Host H S) E Unit) (a : A) (s : Host H S) :
    let c := fields s
    Traced.step (site callback) a s =
      if first c ≠ .yes ∧ second c = .yes then callback a s else (.ok (), s) := by
  simp only [Traced.step, site, fold, restored]
  rfl

def map (π : S → T) (state : Cells H × S) := (state.1, π state.2)

theorem related (π : S → T) (x : A → Step (Host H S) E Unit) (y : A → Step (Host H T) E Unit)
    (call : ∀ a, Sim (Bridge.project (keep (map π))) (x a) (y a)) :
    Traced.SiteSim (Bridge.project (keep (map π))) (site x) (site y) := by
  refine ⟨fun _ => rfl, fun _ _ => rfl, ?_, call⟩
  intro s e
  rfl

open Joined Bridge Delivery srbl_Body srbl_loan
set_option linter.concreteInstances false

structure Hooks (H S D : Type) where
  entry : Unit → Step (Host H S) (Trap D) Unit
  ret : Except (Err D) Bits → Step (Host H S) (Trap D) Unit

def Hooks.sites {D : Type} (x : Hooks H S D) : Traced.Sites (Host H S) (Trap D) D :=
  ⟨site x.entry, site x.ret⟩

variable {D : Type} [C : CallerModel] [L : Errors] [F : @Factory L]

theorem compose (ops : Validation.Operations (Host H S) (Err D))
    (trap : Aeneas.Std.core.convert.From (Trap D) (Err D)) (π : S → T)
    (rp : Report (Resources × Cells H × S) (Err D)) (rm : Report (Resources × Cells H × T) (Err D))
    (diag : ReportSim (keep (map π)) rp rm) (c : Context (Host H T) (Trap D) (Err D))
    (p : Getter (Host H S) (Trap D) (Err D))
    (x : Hooks H S D) (y : Hooks H T D)
    (entry : ∀ a, Sim (project (keep (map π))) (x.entry a) (y.entry a))
    (ret : ∀ a, Sim (project (keep (map π))) (x.ret a) (y.ret a))
    (cx : Convert (Cells H × S) (Trap D)) (cy : Convert (Cells H × T) (Trap D))
    (convert : ∀ phase e s, ((cx phase e s).1, project (keep (map π)) (cx phase e s).2) =
      cy phase e (project (keep (map π)) s))
    (r : Raise (Host H S) D) (m : Raise (Host H T) D)
    (escalation : ∀ bits s, ((r bits s).1, project (keep (map π)) (r bits s).2) = m bits (project (keep (map π)) s))
    (token : Host H S → C.value)
    (cleanup : ∀ err s, project (keep (map π)) (p.cleanup err s) = c.cleanup err (project (keep (map π)) s)) :
    let actual := install (Checked.phases ops trap
      (Traced.traced x.sites (Metered.production (access cx) (prod r token p)))) rp
    let ctx := context rm (normal (Checked.model (Traced.tracedModel y.sites (Metered.model (access cy) (model m c)))))
    Sim (project (keep (map π))) (actual.invoke ()) (ctx.phases.invoke ()) ∧
    ∀ s w, (actual.invoke () s).1 = .ok w →
      ∃ n, SorobanLean.Host.LedgerContext.getLedgerSequence
        (ctx.ledger (Traced.atRead ctx (project (keep (map π)) s))) = .ok n ∧ w = SorobanLean.Host.Value.fromU32 n :=

  Installed.compose ops trap (map π) rp rm diag c p x.sites y.sites
    (related π _ _ entry) (related π _ _ ret) cx cy convert r m escalation token cleanup

end SorobanUniversal.Sequence.TraceCells
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.TraceCells.borrow
#emit_soroban_theorem_type SorobanUniversal.Sequence.TraceCells.restored
#emit_soroban_theorem_type SorobanUniversal.Sequence.TraceCells.fold
#emit_soroban_theorem_type SorobanUniversal.Sequence.TraceCells.run
#emit_soroban_theorem_type SorobanUniversal.Sequence.TraceCells.related
#emit_soroban_theorem_type SorobanUniversal.Sequence.TraceCells.compose
