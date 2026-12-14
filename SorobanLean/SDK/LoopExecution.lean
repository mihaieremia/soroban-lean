import SorobanLean.SDK.TypedStorage
import SorobanLean.SDK.MapReadback
import SorobanLean.SDK.TypedMapAccounting

/-! Semantics of a finite sequence of loop iterations. The iterator supplies
the ordered elements. An explicit state models effects of the body and
`acc` carries Rust locals (including mutable references in a decoded model).
Exhaustion, breaking out of this loop, returning from the function, and
failure are distinguished. The correspondence of a compiler's iterator and
body to these inputs is a separate obligation. -/
namespace SorobanLean.SDK.LoopExecution
open SorobanLean.Host Host.LedgerState

inductive Flow (σ β : Type) where
  | more (acc : σ)
  | stop (acc : σ)
  | leave (value : β)

inductive Exit (σ β : Type) where
  | exhausted (acc : σ)
  | stopped (acc : σ)
  | returned (value : β)

abbrev Body (α σ β ε S : Type) := α → σ → ExceptT ε (StateM S) (Flow σ β)

variable {α σ β ε S : Type} (body : Body α σ β ε S)

def run : List α → σ → ExceptT ε (StateM S) (Exit σ β)
  | [], acc => fun s => (.ok (.exhausted acc), s)
  | x :: xs, acc => fun s =>
    match (body x acc).run s with
    | (.ok (.more next), t) => (run xs next).run t
    | (.ok (.stop next), t) => (.ok (.stopped next), t)
    | (.ok (.leave value), t) => (.ok (.returned value), t)
    | (.error e, t) => (.error e, t)

/-- Exact prefix decomposition. No suffix effect after break, return or failure. -/
theorem append (xs ys : List α) (acc : σ) (s : S) :
    (run body (xs ++ ys) acc).run s =
      match (run body xs acc).run s with
      | (.ok (.exhausted next), t) => (run body ys next).run t
      | other => other := by
  induction xs generalizing acc s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append]
    change run body (x :: (xs ++ ys)) acc s = _
    rw [run]
    cases h : (body x acc).run s with
    | mk r t =>
      unfold ExceptT.run at h
      cases r with
      | error => simp [run, ExceptT.run, h]
      | ok flow =>
        cases flow <;> simp only [ExceptT.run, run, h]
        exact ih _ _

/-- A step rule on reachable loop-head states suffices for arbitrary finite
inputs. The invariant sees remaining elements, so it can also express a
processed prefix relative to a fixed original list. -/
theorem invariant
    (inv : List α → σ → S → Prop)
    (post : Except ε (Exit σ β) → S → Prop)
    (done : ∀ a s, inv [] a s → post (.ok (.exhausted a)) s)
    (step : ∀ x xs a s, inv (x :: xs) a s →
      match (body x a).run s with
      | (.ok (.more next), t) => inv xs next t
      | (.ok (.stop next), t) => post (.ok (.stopped next)) t
      | (.ok (.leave value), t) => post (.ok (.returned value)) t
      | (.error e, t) => post (.error e) t)
    (xs : List α) (a : σ) (s : S) (initial : inv xs a s) :
    post ((run body xs a).run s).1 ((run body xs a).run s).2 := by
  induction xs generalizing a s with
  | nil => exact done a s initial
  | cons x xs ih =>
    have h := step x xs a s initial
    change post (run body (x :: xs) a s).1 (run body (x :: xs) a s).2
    simp only [run]
    cases hb : (body x a).run s with
    | mk r t =>
      rw [hb] at h
      cases r with
      | error => exact h
      | ok f =>
        cases f with
        | more next => exact ih next t h
        | stop | leave => exact h


theorem run_more {x : α} {a b : σ} {s t : S} (xs : List α)
    (more : (body x a).run s = (.ok (.more b), t)) :
    (run body (x :: xs) a).run s = (run body xs b).run t := by
  unfold ExceptT.run at more
  simp only [ExceptT.run, run, more]

/-- Every loop failure has an exact first-failure witness including the
remaining, unevaluated elements and the state at the failing iteration. -/
theorem first_error (xs : List α) (a : σ) (s failed : S) (e : ε)
    (bad : (run body xs a).run s = (.error e, failed)) :
    ∃ before x after b mid, xs = before ++ x :: after ∧
      (run body before a).run s = (.ok (.exhausted b), mid) ∧
      (body x b).run mid = (.error e, failed) := by
  induction xs generalizing a s with
  | nil => cases bad
  | cons x xs ih =>
    cases h : (body x a).run s with
    | mk r t =>
      have step := h
      unfold ExceptT.run at h
      simp only [ExceptT.run, run, h] at bad
      cases r with
      | error err =>
        cases bad
        exact ⟨[], x, xs, a, s, rfl, rfl, step⟩
      | ok f =>
        cases f with
        | more next =>
          obtain ⟨before, y, after, b, mid, eq, done, failedStep⟩ := ih next t bad
          exact ⟨x :: before, y, after, b, mid, by rw [eq]; rfl,
            (run_more body before step).trans done, failedStep⟩
        | stop | leave => cases bad

/-- If the first failing iteration follows a completed prefix, the exact
host error escapes and rollback starts from the original transaction state. -/
theorem failed_iteration (step : Body α σ β HostError State) (before after : List α)
    (x : α) (a b : σ) (s mid failed : State) (e : HostError)
    (prefixDone : (run step before a).run s = (.ok (.exhausted b), mid))
    (bad : (step x b).run mid = (.error e, failed)) :
    runTx (run step (before ++ x :: after) a) s = (.error e, rollbackChild s failed) := by
  unfold runTx
  rw [append, prefixDone]
  unfold ExceptT.run at bad
  simp only [ExceptT.run, run, bad]


theorem failure_iff (step : Body α σ β HostError State) (xs : List α) (a : σ)
    (s t : State) (e : HostError) :
    runTx (run step xs a) s = (.error e, t) ↔
      ∃ before x after b mid failed, xs = before ++ x :: after ∧
        (run step before a).run s = (.ok (.exhausted b), mid) ∧
        (step x b).run mid = (.error e, failed) ∧ t = rollbackChild s failed := by
  constructor
  · intro bad
    unfold runTx at bad
    cases executed : (run step xs a).run s with
    | mk r failed =>
      rw [executed] at bad
      cases r with
      | ok => cases bad
      | error err =>
        cases bad
        obtain ⟨before, x, after, b, mid, eq, done, stopped⟩ := first_error step xs a s failed _ executed
        exact ⟨before, x, after, b, mid, failed, eq, done, stopped, rfl⟩
  · rintro ⟨before, x, after, b, mid, failed, rfl, done, bad, rfl⟩
    exact failed_iteration step before after x a b s mid failed e done bad

/-- Prove a postcondition on the ledger visible outside the transaction,
taking account of the failed frame's event and authorization handling. -/
theorem transaction_invariant (step : Body α σ β HostError State)
    (xs : List α) (a : σ) (s : State)
    (inv : List α → σ → State → Prop)
    (post : Except HostError (Exit σ β) → State → Prop)
    (initial : inv xs a s)
    (done : ∀ b t, inv [] b t → post (.ok (.exhausted b)) t)
    (preserve : ∀ x rest b t, inv (x :: rest) b t →
      match (step x b).run t with
      | (.ok (.more next), u) => inv rest next u
      | (.ok (.stop next), u) => post (.ok (.stopped next)) u
      | (.ok (.leave value), u) => post (.ok (.returned value)) u
      | (.error e, u) => post (.error e) (rollbackChild s u)) :
    post (runTx (run step xs a) s).1 (runTx (run step xs a) s).2 := by
  let finish : Except HostError (Exit σ β) → State → Prop := fun r t =>
    match r with
    | .ok value => post (.ok value) t
    | .error e => post (.error e) (rollbackChild s t)
  have h := invariant step inv finish done (by
    intro x rest b t head
    have result := preserve x rest b t head
    cases act : (step x b).run t with
    | mk r u =>
      rw [act] at result
      cases r with
      | error => exact result
      | ok f => cases f <;> exact result) xs a s initial
  unfold runTx
  cases exec : (run step xs a).run s with
  | mk r t =>
    rw [exec] at h
    cases r <;> exact h

section MapUpdates

variable {κ ν : Type} (schema : StoredMap.Schema κ ν)
open CollectionAbi (Entries)

def assign : Body (κ × ν) Entries Empty (Map.Error Empty) Unit :=
  fun p m s =>
    match Map.set StoredMap.cmp m (schema.key.encode p.1) (schema.value.encode p.2) with
    | .ok next => (.ok (.more next), s)
    | .error e => (.error e, s)

/-- The map writer's SDK model and a loop of mutable assignments agree on
all inputs, including the first failed assignment. -/
theorem assignments (xs : List (κ × ν)) (m : Entries) :
    (run (assign schema) xs m).run () =
      ((StoredMap.populate schema m xs).map Exit.exhausted, ()) := by
  induction xs generalizing m with
  | nil => rfl
  | cons p xs ih =>
    obtain ⟨k,v⟩ := p
    change run (assign schema) ((k,v) :: xs) m () = _
    rw [run, StoredMap.populate]
    cases h : Map.set StoredMap.cmp m (schema.key.encode k) (schema.value.encode v) with
    | error => simp [assign, ExceptT.run, h, Except.map, Bind.bind, Except.bind]
    | ok n =>
      simp only [assign, ExceptT.run, h, Bind.bind, Except.bind]
      exact ih n

theorem assignments_iff (xs : List (κ × ν)) (m n : Entries) :
    (run (assign schema) xs m).run () = (.ok (.exhausted n), ()) ↔
      StoredMap.populate schema m xs = .ok n := by
  rw [assignments]
  cases StoredMap.populate schema m xs <;> constructor <;> intro h <;> cases h <;> rfl

theorem assignment_readback [DecidableEq κ] (xs : List (κ × ν)) (m n : Entries)
    (ordered : CollectionAbi.Ordered m)
    (ok : (run (assign schema) xs m).run () = (.ok (.exhausted n), ())) (q : κ) :
    Map.get StoredMap.cmp schema.value.decode n (schema.key.encode q) =
      StoredMap.lookupAfter q xs (Map.get StoredMap.cmp schema.value.decode m (schema.key.encode q)) := by
  exact StoredMap.populate_lookup schema xs ordered ((assignments_iff schema xs m n).mp ok) q

open StorageCodecs

/-- Apply finite-sum accounting to an arbitrary number of successful
loop iterations, including repeated writes to one key. -/
theorem assignment_sum [DecidableEq κ] (key : ValCodec κ) (value : ValCodec ν)
    (amount : ν → Int) (before : OrderedMap key ν) (xs : List (κ × ν)) (after : Entries)
    (ok : (run (assign (OrderedMap.schema key value)) xs
      (OrderedMap.entries key value before)).run () = (.ok (.exhausted after), ())) :
    ∃ (ys : OrderedMap key ν) (delta : Int), after = OrderedMap.entries key value ys ∧
      StoredMap.fieldChange key value amount before xs = .ok delta ∧
      Map.sumBy amount ys.val = Map.sumBy amount before.val + delta :=
  StoredMap.field_sum key value amount before xs ((assignments_iff _ _ _ _).mp ok)

end MapUpdates
end SorobanLean.SDK.LoopExecution
#assert_module_standard_axioms
