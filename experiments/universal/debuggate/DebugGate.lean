import Cells
import Escalation
import ShadowFlow

namespace SorobanUniversal.Sequence.DebugGate
open Failure.Diagnostic
variable {H S : Type}

/-- Triple of closure permission, previous shadow bit and updated payload. -/
structure Shadow (S : Type) where
  enter : S → Bool × Bool × S
  leave : Bool → S → S

def heapShadow (p : Nat) : Shadow BudgetWriteback.Heap :=
  ⟨ShadowBudget.enter p, ShadowBudget.leave p⟩

/-- Embed the budget heap into a larger diagnostic state, threading the
    selected heap only. The caller supplies the heap field update. -/
def embedded (ptr : S → Nat) (heap : S → BudgetWriteback.Heap)
    (update : S → BudgetWriteback.Heap → S) : Shadow S where
  enter := fun s =>
    let (ok, prev, h) := ShadowBudget.enter (ptr s) (heap s)
    (ok, prev, update s h)
  leave := fun prev s => update s (ShadowBudget.leave (ptr s) prev (heap s))

structure Frame (H S : Type) where
  trace : TraceCells.Cells H
  levelFlag : BitVec 64
  isDebug : Bool
  eventFlag : BitVec 64
  saved : List Bool
  rest : S

/-- The two writes are independent RefCell attempts. On success the
    exclusive guard goes out of scope before the next operation. -/
def write (c : TraceCells.Cells H) (value : Bool) : TraceCells.Cells H :=
  if c.disableFlag = 0#64 then {c with disabled := value} else c

def close (b : Shadow S) (s : Frame H S) : Frame H S :=
  match s.saved with
  | [] => s
  | prev :: tail =>
    {s with trace := write s.trace false, levelFlag := s.levelFlag - 1, saved := tail, rest := b.leave prev s.rest}

def gate (b : Shadow S) (s : Frame H S) : Bool × Frame H S :=
  if 0 < (s.levelFlag + 1).toInt ∧ s.isDebug = true then
    let (ok, prev, u) := b.enter s.rest
    let t := {s with trace := write s.trace true, levelFlag := s.levelFlag + 1, saved := prev :: s.saved, rest := u}
    if ok then (true, t) else (false, close b t)
  else (false, s)

def borrowEvents (s : Frame H S) : Bool × Frame H S :=
  if s.eventFlag = 0#64 then (true, {s with eventFlag := 0 - 1}) else (false, s)

def releaseEvents (s : Frame H S) : Frame H S :=
  {s with eventFlag := s.eventFlag + 1}

def ops (b : Shadow S) (k : Stage → S → Bool × S) : Ops (Frame H S) where
  debug := gate b
  restore := close b
  borrowEvents := borrowEvents
  releaseEvents := releaseEvents
  stage := fun phase s => ((k phase s.rest).1, {s with rest := (k phase s.rest).2})

def hooks (b : Shadow S) (k : Stage → S → Bool × S) (cid : S → Option (BitVec 256))
    (append : Escalation.DiagnosticEvent → S → S) : Escalation.Hooks (Frame H S) where
  ops := ops b k
  sampled := fun s => cid s.rest
  pushEvent := fun e s => {s with rest := append e s.rest}

theorem write_exit (c : TraceCells.Cells H) :
    write (write c true) false =
      if c.disableFlag = 0#64 then {c with disabled := false} else c := by
  by_cases h : c.disableFlag = 0#64 <;> simp [write, h]

theorem skipped (b : Shadow S) (s : Frame H S)
    (why : ¬ LedgerBorrow.available s.levelFlag ∨ s.isDebug = false) :
    gate b s = (false, s) := by
  rcases why with h | h <;> simp only [gate, LedgerBorrow.wrapping_test, h] <;> simp

theorem failed (b : Shadow S) (s : Frame H S) (prev : Bool) (u : S)
    (available : LedgerBorrow.available s.levelFlag) (on : s.isDebug = true)
    (reject : b.enter s.rest = (false, prev, u)) :
    gate b s = (false, {s with trace := write s.trace false, rest := b.leave prev u}) := by
  simp only [gate, LedgerBorrow.wrapping_test, available, on, reject, close, write_exit, and_self, ite_true, Bool.false_eq_true, ite_false, BitVec.add_sub_cancel]
  rfl

theorem entered (b : Shadow S) (s : Frame H S) (prev : Bool) (u : S)
    (available : LedgerBorrow.available s.levelFlag) (on : s.isDebug = true)
    (allow : b.enter s.rest = (true, prev, u)) :
    gate b s = (true, {s with trace := write s.trace true, levelFlag := s.levelFlag + 1, saved := prev :: s.saved, rest := u}) := by
  simp only [gate, LedgerBorrow.wrapping_test, available, on, allow, and_self, ite_true]

theorem guard (s : Frame H S) :
    if s.eventFlag = 0#64 then
      (borrowEvents s).1 = true ∧ (borrowEvents s).2.eventFlag.toInt = -1 ∧
        releaseEvents (borrowEvents s).2 = s
    else borrowEvents s = (false, s) := by
  split
  · rename_i h; simp [borrowEvents, releaseEvents, h]; rw [← h]
  · rename_i h; simp [borrowEvents, h]

theorem heap_result (p : Nat) (s : Frame H BudgetWriteback.Heap)
    (available : LedgerBorrow.available s.levelFlag) (on : s.isDebug = true)
    (f : BudgetWriteback.Heap → BudgetWriteback.Heap) :
    let b := heapShadow p
    let result := debug (ops b (fun _ x => (true,x))) (fun t => (true, {t with rest := f t.rest})) s
    result.2.rest = ShadowBudget.shadow p f s.rest := by
  simp only [debug, ops, heapShadow, gate, LedgerBorrow.wrapping_test, available, on,
    and_self, ite_true, ShadowBudget.shadow]
  cases ShadowBudget.enter p s.rest with
  | mk ok data => cases ok <;> rfl

/-- Include the original disabled bit when the trace cell is busy. An
    accessible cell has a specified exit value, proved separately below. -/
def view (s : Frame H S) :=
  (write s.trace false, s.levelFlag, s.isDebug, s.eventFlag, s.saved)

def Keeps (f : Frame H S → Bool × Frame H S) : Prop :=
  ∀ s, view (f s).2 = view s

theorem write_again (c : TraceCells.Cells H) (v : Bool) :
    write (write c v) false = write c false := by
  by_cases h : c.disableFlag = 0#64 <;> simp [write, h]

variable (b : Shadow S) (k : Stage → S → Bool × S) (cid : S → Option (BitVec 256))
  (append : Escalation.DiagnosticEvent → S → S) (bits : Aeneas.Std.U64) (msg : String)

local notation "op" => Escalation.adapt (hooks (H := H) b k cid append) bits msg

theorem exit (f : Frame H S → Bool × Frame H S) (inv : Keeps f) (s : Frame H S)
    (available : LedgerBorrow.available s.levelFlag) (on : s.isDebug = true) :
    let t := (debug (op) f s).2
    view t = view s ∧ t.trace = write s.trace false := by
  cases h : b.enter s.rest with
  | mk ok pair =>
    obtain ⟨prev, u⟩ := pair
    dsimp only
    rw [debug, show (op).debug = gate b from rfl, show (op).restore = close b from rfl]
    cases ok
    · rw [failed b s prev u available on h]; simp only [view, write_again, and_self]
    · rw [entered b s prev u available on h]
      let t := {s with trace := write s.trace true, levelFlag := s.levelFlag + 1, saved := prev :: s.saved, rest := u}
      have keep := inv t
      simp only [view, t, write_again, Prod.mk.injEq] at keep
      obtain ⟨tr, fl, lvl, ev, stack⟩ := keep
      simp only [close, view, tr, fl, lvl, ev, stack, BitVec.add_sub_cancel, write_again, and_self]

theorem gate_keeps (f : Frame H S → Bool × Frame H S) (inv : Keeps f) :
    Keeps (debug (op) f) := by
  intro s
  by_cases h : LedgerBorrow.available s.levelFlag ∧ s.isDebug = true
  · exact (exit b k cid append bits msg f inv s h.1 h.2).1
  · have no : ¬LedgerBorrow.available s.levelFlag ∨ s.isDebug = false := by
      by_cases ok : LedgerBorrow.available s.levelFlag
      · right; exact Bool.eq_false_iff.mpr (fun x => h ⟨ok,x⟩)
      · exact .inl ok
    have deny : (op).debug s = (false,s) := skipped b s no
    simp only [debug, deny]

theorem build_keeps (ls : List Stage) : Keeps (steps (op) ls) := by
  induction ls with
  | nil => intro s; rfl
  | cons phase tl ih =>
    intro s
    have stage : view ((op).stage phase s).2 = view s := by
      cases phase <;> try rfl
      simp only [Escalation.adapt, hooks, ops]
      cases (k .charge s.rest).1 <;> rfl
    rw [steps]
    cases h : (op).stage phase s with
    | mk x t =>
      rw [h] at stage
      cases x
      · exact stage
      · exact (ih t).trans stage

theorem attempt_keeps : Keeps (attempt (op) build push) := by
  have recd : Keeps (record (op) build push) := by
    apply gate_keeps
    intro s
    dsimp only
    have inv := build_keeps (H := H) b k cid append bits msg build s
    cases h : steps (op) build s with
    | mk x t =>
      rw [h] at inv
      cases x
      · exact inv
      · exact (gate_keeps b k cid append bits msg _ (build_keeps b k cid append bits msg push) t).trans inv
  intro s
  by_cases h : s.eventFlag = 0#64
  · let t := {s with eventFlag := 0 - 1}
    have acq : (op).borrowEvents s = (true,t) := by
      change borrowEvents s = _
      simp [borrowEvents,h,t]
    have inv := recd t
    simp only [view, Prod.mk.injEq] at inv
    obtain ⟨tr, fl, lvl, ev, stack⟩ := inv
    rw [attempt, acq]
    change view (releaseEvents (record (op) build push t).2) = _
    simp only [view, releaseEvents, tr, fl, lvl, ev, stack, t, BitVec.sub_add_cancel, h]
    rfl
  · have deny : (op).borrowEvents s = (false,s) := by
      change borrowEvents s = _
      simp [borrowEvents,h]
    simp only [attempt, deny]

theorem cleanup (s : Frame H S) :
    let result := Escalation.effect (hooks b k cid append) bits msg s
    view result.2 = view s ∧
    result.2.trace = if LedgerBorrow.available s.levelFlag ∧ s.isDebug = true then
      write s.trace false else s.trace := by
  dsimp only
  constructor
  · exact gate_keeps b k cid append bits msg _ (attempt_keeps b k cid append bits msg) s
  · split
    · rename_i h
      exact (exit b k cid append bits msg _ (attempt_keeps b k cid append bits msg) s h.1 h.2).2
    · rename_i h
      have deny : (op).debug s = (false,s) := by
        apply skipped
        by_cases ok : LedgerBorrow.available s.levelFlag
        · right; exact Bool.eq_false_iff.mpr (fun x => h ⟨ok,x⟩)
        · exact .inl ok
      simp only [Escalation.effect, debug, deny]

theorem denied (s : Frame H S) (prev : Bool) (u : S)
    (available : LedgerBorrow.available s.levelFlag) (on : s.isDebug = true)
    (reject : b.enter s.rest = (false, prev, u)) :
    Escalation.effect (hooks b k cid append) bits msg s =
      (false, {s with trace := write s.trace false, rest := b.leave prev u}) := by
  have h : (op).debug s = _ := failed b s prev u available on reject
  simp only [Escalation.effect, debug, h]

theorem event_busy (s : Frame H S) (prev : Bool) (u : S)
    (available : LedgerBorrow.available s.levelFlag) (on : s.isDebug = true)
    (allow : b.enter s.rest = (true, prev, u)) (busy : s.eventFlag ≠ 0#64) :
    Escalation.effect (hooks b k cid append) bits msg s =
      (false, {s with trace := write s.trace false, rest := b.leave prev u}) := by
  have h : (op).debug s = _ := entered b s prev u available on allow
  have br : (op).borrowEvents = borrowEvents := rfl
  have done : (op).restore = close b := rfl
  simp only [Escalation.effect, debug, h, attempt, br, borrowEvents, busy, ite_false, done,
    close, write_again, BitVec.add_sub_cancel]

variable {T : Type}

def map (π : S → T) (s : Frame H S) : Frame H T :=
  ⟨s.trace, s.levelFlag, s.isDebug, s.eventFlag, s.saved, π s.rest⟩

theorem compatible (π : S → T) (c : Shadow T) (l : Stage → T → Bool × T)
    (id' : T → Option (BitVec 256)) (push' : Escalation.DiagnosticEvent → T → T)
    (entry : ∀ s, c.enter (π s) = ((b.enter s).1, (b.enter s).2.1, π (b.enter s).2.2))
    (leave : ∀ p s, π (b.leave p s) = c.leave p (π s))
    (stage : ∀ a, Escalation.Maps π (k a) (l a))
    (sample : ∀ s, cid s = id' (π s)) (insert : ∀ e s, π (append e s) = push' e (π s)) :
    Escalation.Compatible (map (H := H) π) (hooks b k cid append) (hooks c l id' push') := by
  constructor
  · intro s
    simp only [hooks, ops, gate, map, entry]
    split
    · split <;> simp [Prod.map, map, close, leave]
    · rfl
  · intro s
    simp only [hooks, ops, close, map]
    cases h : s.saved <;> simp [h, leave]
  · intro s
    simp only [hooks, ops, borrowEvents, map]
    split <;> rfl
  · intro s; rfl
  · intro a s
    simp only [hooks, ops, map, ← stage a s.rest]
    rfl
  · intro s; exact sample s.rest
  · intro e s; simp [hooks, map, insert]

end SorobanUniversal.Sequence.DebugGate
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.DebugGate.write_exit
#emit_soroban_theorem_type SorobanUniversal.Sequence.DebugGate.skipped
#emit_soroban_theorem_type SorobanUniversal.Sequence.DebugGate.failed
#emit_soroban_theorem_type SorobanUniversal.Sequence.DebugGate.entered
#emit_soroban_theorem_type SorobanUniversal.Sequence.DebugGate.guard
#emit_soroban_theorem_type SorobanUniversal.Sequence.DebugGate.heap_result
#emit_soroban_theorem_type SorobanUniversal.Sequence.DebugGate.write_again
#emit_soroban_theorem_type SorobanUniversal.Sequence.DebugGate.exit
#emit_soroban_theorem_type SorobanUniversal.Sequence.DebugGate.gate_keeps
#emit_soroban_theorem_type SorobanUniversal.Sequence.DebugGate.build_keeps
#emit_soroban_theorem_type SorobanUniversal.Sequence.DebugGate.attempt_keeps
#emit_soroban_theorem_type SorobanUniversal.Sequence.DebugGate.cleanup
#emit_soroban_theorem_type SorobanUniversal.Sequence.DebugGate.denied
#emit_soroban_theorem_type SorobanUniversal.Sequence.DebugGate.event_busy
#emit_soroban_theorem_type SorobanUniversal.Sequence.DebugGate.compatible
