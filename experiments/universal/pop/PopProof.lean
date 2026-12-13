import PopCode
namespace Failure.Pop
open Journal

variable {L : Layout} (o : Ops L) (rp : Point L) (depth : Nat) (a : Outer L)

def pop (res : Exit L) (s : State L) :=
  execute o rp depth res (match res with | .ok _ => commitOps | .error _ => abortOps) s

def finish (res : Exit L) (s : State L) :=
  match a.beforePop res s with
  | (.error e, t) => (Except.error e, t)
  | (.ok (), t) => pop o rp depth res t

def exitFrame (completed : Exit L × State L) :=
  let prepared := prepare a completed
  finish o rp depth a prepared.1 prepared.2

theorem hook_failure (res : Exit L) (s t : State L) (e : L.Error)
    (h : a.beforePop res s = (.error e, t)) :
    finish o rp depth a res s = (.error e, t) := by simp [finish, h]

theorem callback_error (s t : State L) (e : L.Error)
    (h : a.beforePop (.error e) s = (.ok (), t)) :
    exitFrame o rp depth a (.error e, s) = execute o rp depth (.error e) abortOps t := by
  simp [exitFrame, prepare, flush, finish, h, pop]

theorem persist_failure (s t u w : State L) (v v' : L.Value) (e : L.Error)
    (hn : a.normalize v s = (.ok v', t)) (hp : a.persist t = (.error e, u))
    (h : a.beforePop (.error e) u = (.ok (), w)) :
    exitFrame o rp depth a (.ok v, s) = execute o rp depth (.error e) abortOps w := by
  simp [exitFrame, prepare, hn, flush, hp, finish, h, pop]

theorem reload_failure (s t u w z : State L) (v v' : L.Value) (e : L.Error)
    (hn : a.normalize v s = (.ok v', t)) (hp : a.persist t = (.ok true, u))
    (hr : a.reload u = (.error e, w)) (h : a.beforePop (.error e) w = (.ok (), z)) :
    exitFrame o rp depth a (.ok v, s) = execute o rp depth (.error e) abortOps z := by
  simp [exitFrame, prepare, hn, flush, hp, hr, finish, h, pop]

theorem normalize_error (s t u : State L) (v : L.Value) (e : L.Error)
    (hn : a.normalize v s = (.error e, t)) (h : a.beforePop (.error e) t = (.ok (), u)) :
    exitFrame o rp depth a (.ok v, s) = execute o rp depth (.error e) abortOps u := by
  simp [exitFrame, prepare, hn, flush, finish, h, pop]

def Quiet := ∀ g s, o.fail g s = none

theorem authorize_ok (h : Quiet o) (k : K L) (s : State L) :
    authorize o k s = k (track o s) := by
  by_cases b : s.authDepth = 0 <;> simp [authorize, guardAt, h _ _, b, track]

def reverted (s : State L) :=
  track o {s with
    stack := s.stack.tail, storage := rp.storage,
    events := rollback rp.mark s.events, trackers := o.restore rp.auth s.trackers}

def returned (s : State L) := track o {s with stack := s.stack.tail}

theorem rollback_state (h : Quiet o) (s : State L) (ctx : L.Context) (amount : Nat)
    (tail : List (L.Context × Nat)) (stack : s.stack = (ctx, amount) :: tail) (e : L.Error) :
    pop o rp tail.length (.error e) s =
      (.error e, {reverted o rp s with net := s.net - amount}) := by
  by_cases b : amount = 0 <;> by_cases c : s.authDepth = 0 <;>
    simp [pop, execute, abortOps, interpret, guardAt, h _ _, authorize_ok o h, reverted,
      stack, track, b, c]

theorem commit_state (h : Quiet o) (s : State L) (ctx : L.Context) (amount : Nat)
    (tail : List (L.Context × Nat)) (stack : s.stack = (ctx, amount) :: tail) (v : L.Value) :
    pop o rp tail.length (.ok v) s =
      (.ok v, {returned o s with net := s.net - amount}) := by
  by_cases b : amount = 0 <;> by_cases c : s.authDepth = 0 <;>
    simp [pop, execute, commitOps, interpret, guardAt, h _ _, authorize_ok o h, returned,
      stack, track, b, c]

theorem effects (h : Quiet o) (s : State L) (ctx : L.Context) (amount : Nat)
    (tail : List (L.Context × Nat)) (stack : s.stack = (ctx, amount) :: tail) (e : L.Error)
    (prior recent : List (L.Event × Bool)) (mark : rp.mark = prior.length)
    (log : s.events = prior ++ recent) :
    let t := (pop o rp tail.length (.error e) s).2
    t.storage = rp.storage ∧ t.events = prior ++ recent.map (fun x => (x.1, false)) ∧
    t.events.map Prod.fst = s.events.map Prod.fst ∧ t.authDepth = s.authDepth - 1 ∧
    t.stack = tail ∧ t.net = s.net - amount ∧ t.peak = s.peak ∧ t.rest = s.rest := by
  rw [rollback_state o rp h s ctx amount tail stack e]
  have payload := Journal.payloads s.events rp.mark
  rw [mark, log, Journal.suffix] at payload
  by_cases c : s.authDepth = 0 <;>
    simp [reverted, track, stack, c, mark, log, Journal.suffix, payload]

theorem missing_after_auth (h : Quiet o) (s : State L) (stack : s.stack = []) (e : L.Error) :
    pop o rp depth (.error e) s = reject (o.error .unmatched (reverted o rp s)) := by
  simp [pop, execute, abortOps, interpret, guardAt, h _ _, authorize_ok o h, reverted, stack]

theorem late_mismatch (h : Quiet o) (s : State L) (ctx : L.Context) (amount : Nat)
    (tail : List (L.Context × Nat)) (stack : s.stack = (ctx, amount) :: tail) (e : L.Error)
    (wrong : depth ≠ tail.length) :
    pop o rp depth (.error e) s =
      reject (o.error .mismatch {reverted o rp s with net := s.net - amount}) := by
  by_cases b : amount = 0 <;> by_cases c : s.authDepth = 0 <;>
    simp [pop, execute, abortOps, interpret, guardAt, h _ _, authorize_ok o h, reverted,
      stack, track, b, c, wrong]

theorem events_failure (s : State L) (e : L.Error) (f : Failed L)
    (h : o.fail .context s = none)
    (hs : o.fail .storage {s with stack := s.stack.tail} = none)
    (he : o.fail .events {s with stack := s.stack.tail, storage := rp.storage} = some f) :
    pop o rp depth (.error e) s = reject f := by
  simp [pop, execute, abortOps, interpret, guardAt, h, hs, he]

theorem restore_failure (s : State L) (e : L.Error) (f : Failed L)
    (h : o.fail .context s = none)
    (hs : o.fail .storage {s with stack := s.stack.tail} = none)
    (he : o.fail .events {s with stack := s.stack.tail, storage := rp.storage} = none)
    (hm : o.fail .manager {s with stack := s.stack.tail, storage := rp.storage, events := rollback rp.mark s.events} = none)
    (ha : o.fail .restore {s with stack := s.stack.tail, storage := rp.storage, events := rollback rp.mark s.events} = some f) :
    pop o rp depth (.error e) s = reject f := by
  simp [pop, execute, abortOps, interpret, guardAt, h, hs, he, hm, ha]

theorem refund_failure (s : State L) (ctx : L.Context) (amount : Nat) (charged : amount ≠ 0)
    (tail : List (L.Context × Nat)) (stack : s.stack = (ctx, amount) :: tail) (e : L.Error)
    (f : Failed L) (prior : ∀ g t, g ≠ .refund → o.fail g t = none)
    (hf : o.fail .refund (reverted o rp s) = some f) :
    pop o rp depth (.error e) s = reject f := by
  have clear (k : K L) (t : State L) : authorize o k t = k (track o t) := by
    by_cases b : t.authDepth = 0 <;>
      simp [authorize, guardAt, prior, b, track]
  simp [pop, execute, abortOps, interpret, guardAt, prior, clear, stack, charged]
  unfold reverted at hf
  rw [stack] at hf
  simp_all only [List.tail_cons]

theorem commit_without_persistence (s t u w : State L) (v v' : L.Value)
    (hn : a.normalize v s = (.ok v', t)) (hp : a.persist t = (.ok false, u))
    (h : a.beforePop (.ok v') u = (.ok (), w)) :
    exitFrame o rp depth a (.ok v, s) = execute o rp depth (.ok v') commitOps w := by
  simp [exitFrame, prepare, hn, flush, hp, finish, h, pop]

end Failure.Pop
#assert_module_standard_axioms
#emit_soroban_theorem_type Failure.Pop.hook_failure
#emit_soroban_theorem_type Failure.Pop.callback_error
#emit_soroban_theorem_type Failure.Pop.persist_failure
#emit_soroban_theorem_type Failure.Pop.reload_failure
#emit_soroban_theorem_type Failure.Pop.normalize_error
#emit_soroban_theorem_type Failure.Pop.authorize_ok
#emit_soroban_theorem_type Failure.Pop.rollback_state
#emit_soroban_theorem_type Failure.Pop.commit_state
#emit_soroban_theorem_type Failure.Pop.effects
#emit_soroban_theorem_type Failure.Pop.missing_after_auth
#emit_soroban_theorem_type Failure.Pop.late_mismatch
#emit_soroban_theorem_type Failure.Pop.events_failure
#emit_soroban_theorem_type Failure.Pop.restore_failure
#emit_soroban_theorem_type Failure.Pop.refund_failure
#emit_soroban_theorem_type Failure.Pop.commit_without_persistence
