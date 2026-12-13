import Attached

namespace SorobanUniversal.Sequence.Ownership
open Aeneas Aeneas.Std srbl_host30 ProductionFlow Metered LiveSchedule CallerFuel
open soroban_env_host.vm.fuel_refillable
open Joined Delivery Bridge CallerSelect srbl_loan
set_option linter.concreteInstances false

local instance : StoreProjection := DisabledMeter.projection
local instance : srbl_Body.CallerModel := model

variable {S D : Type} (src : FuelRefillable C) (base : Methods) (c : C)
    (rp : Report (Resources × S) (Err D)) (x : Traced.Sites (World S) (Trap D) D)
    (cx : Convert S (Trap D)) (r : Raise (World S) D)

def entered (s : World S) := (Traced.step x.entry () s).2
def settled (s : World S) := next cx (entered x s) .settlement
def wrapped (s : World S) := next cx (settled x cx s) .dispatch
def returned (s : World S) :=
  let out := Observed.result rp s
  (Traced.step x.ret out.1 out.2).2

def lookupState (s : World S) :=
  let t := returned rp x s
  match (Observed.result rp s).1 with
  | .error e => (r e.error t).2
  | .ok _ => t

structure Frames : Prop where
  entry : ∀ s, view (entered x s) = view s
  report : ∀ ev s, fields (rp ev s).2.1 = view s
  ret : ∀ a s, view (Traced.step x.ret a s).2 = view s
  raise : ∀ e s, view (r e s).2 = view s
  err : KeepsError cx

theorem retained (s : World S) (h : Frames rp x cx r) :
    view (lookupState rp x r s) = view s := by
  have rep : view (Observed.result rp s).2 = view s := by
    change view (Bridge.read rp s).2 = _
    unfold Bridge.read
    rw [LedgerBorrow.refinement]
    by_cases ok : LedgerBorrow.available s.flag <;> cases s.ledger <;>
      simp only [ok, ↓reduceIte]
    all_goals exact h.report _ _
  have ret : view (returned rp x s) = view s := (h.ret _ _).trans rep
  unfold lookupState
  cases (Observed.result rp s).1 with
  | ok => exact ret
  | error e => exact (h.raise _ _).trans ret

variable [L : Errors] [F : @Factory L]
    (ops : Validation.Operations (World S) (Err D))
    (trap : core.convert.From (Trap D) (Err D)) (p : Getter (World S) (Trap D) (Err D))

def path (s : World S) :=
  (CallerSelect.execute (Observed.guards ops trap rp p x cx r (token c) s) Projected.program).1

def accessLoan (s : World S) :=
  let host := wrapped x cx s
  @CallerProof.shadow model (types (Resources × S) (Err D)) L F
    (@HostGetter.access (types (Resources × S) (Err D)) (fun t => (Bridge.read rp t).1))
    host (token c host) (path c rp x cx r ops trap p s)

def getterResult (s : World S) :=
  @HostGetter.outcome (types (Resources × S) (Err D)) (Bridge.read rp s).1

theorem loan (s : World S)
    (hit : CallerFlow.Step.lookup ∈ path c rp x cx r ops trap p s) :
    let host := wrapped x cx s
    let caller := token c host
    accessLoan c rp x cx r ops trap p s =
      some (.ok (getterResult rp host, .Ok caller, CallerProof.restore caller)) :=
  Observed.loan_at_lookup ops trap rp p x cx r (token c) s hit

def finish (t : World S) (input : Result (core.result.Result U64 (Err D) ×
    core.result.Result C L.value × (core.result.Result C L.value → Option C))) :
    Result (Reply Unit × Option C) := do
  let pair ← input
  match pair.2.1 with
  | .Ok borrowed =>
    let out ← run src borrowed cx t .replenish
    Result.ok (out.1, pair.2.2 (.Ok out.2))
  | .Err _ => Result.fail .panic

omit F in
theorem finish_eq (t : World S) (input : core.result.Result U64 (Err D))
    (borrowed updated : C) (reply : Reply Unit)
    (executed : run src borrowed cx t .replenish = .ok (reply, updated)) :
    finish src cx t (.ok (input, .Ok borrowed, CallerProof.restore borrowed)) =
      .ok (reply, some updated) := by
  simp only [finish, bind_ok, executed]
  rfl

def release (s : World S) : Option (Result (Reply Unit × Option C)) :=
  Option.map (finish src cx (lookupState rp x r (wrapped x cx s)))
    (accessLoan c rp x cx r ops trap p s)

theorem absent (s : World S)
    (miss : CallerFlow.Step.lookup ∉ path c rp x cx r ops trap p s) :
    release src c rp x cx r ops trap p s = none := by
  unfold release accessLoan
  generalize path c rp x cx r ops trap p s = steps at *
  have no : steps ≠ CallerProof.reaching := fun eq => miss (by rw [eq]; simp [CallerProof.reaching])
  unfold CallerProof.shadow
  split
  · contradiction
  · rfl

omit L F in
theorem success (s : World S) (phase : Phase)
    (ok : (Metered.step (access cx) phase s).1.isOk = true) :
    status cx s phase = .Ok () := by
  let out := outcome ((access cx).load phase s) phase
  change ((access cx).commit phase out s).1.isOk = true at ok
  change out.1 = _
  simp only [LiveSchedule.access] at ok
  cases h : out.1 with
  | Ok => rfl
  | Err e => rw [h] at ok; contradiction

theorem prefix_ok (s : World S)
    (hit : CallerFlow.Step.lookup ∈ path c rp x cx r ops trap p s) :
    status cx (entered x s) .settlement = .Ok () ∧
    status cx (settled x cx s) .dispatch = .Ok () := by
  have reached := (CallerSelect.lookup _).mp hit
  simp only [reaches, constructed, Bool.and_eq_true] at reached
  exact ⟨success cx _ _ reached.1.1.1.2, success cx _ _ reached.1.1.2⟩

include base in
theorem sequence (s : World S) (a : Attached c s) (h : Frames rp x cx r)
    (hit : CallerFlow.Step.lookup ∈ path c rp x cx r ops trap p s) :
    let start := entered x s
    let paid := settled x cx s
    let host := wrapped x cx s
    let ready := lookupState rp x r host
    let done := next cx ready .replenish
    run src c cx start .settlement = .ok (.Ok (), token c paid) ∧
    run src (token c paid) cx paid .dispatch = .ok (.Ok (), token c host) ∧
    accessLoan c rp x cx r ops trap p s =
      some (.ok (getterResult rp host, .Ok (token c host), CallerProof.restore (token c host))) ∧
    Attached (token c host) ready ∧
    release src c rp x cx r ops trap p s =
      some (.ok (status cx ready .replenish, some (token c done))) ∧
    Attached (token c done) done ∧ put (token c done) (counter c) = c := by
  have ok := prefix_ok c rp x cx r ops trap p s hit
  have first := advance src base c cx (entered x s) .settlement (framed c _ _ (h.entry s) a) h.err
  have second := advance src base (token c (settled x cx s)) cx (settled x cx s) .dispatch first.2 h.err
  have held := framed (token c (wrapped x cx s)) _ _ (retained rp x cx r (wrapped x cx s) h) second.2
  have last := advance src base (token c (wrapped x cx s)) cx _ .replenish held h.err
  have borrowed := loan c rp x cx r ops trap p s hit
  refine ⟨?_, ?_, borrowed, held, ?_, last.2, rfl⟩
  · rw [← ok.1]; exact first.1
  · rw [← ok.2]; exact second.1
  · simp only [release, borrowed, Option.map]
    exact congrArg some (finish_eq src cx _ _ _ _ _ last.1)
end SorobanUniversal.Sequence.Ownership
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Ownership.retained
#emit_soroban_theorem_type SorobanUniversal.Sequence.Ownership.loan
#emit_soroban_theorem_type SorobanUniversal.Sequence.Ownership.absent
#emit_soroban_theorem_type SorobanUniversal.Sequence.Ownership.success
#emit_soroban_theorem_type SorobanUniversal.Sequence.Ownership.prefix_ok
#emit_soroban_theorem_type SorobanUniversal.Sequence.Ownership.sequence
#emit_soroban_theorem_type SorobanUniversal.Sequence.Ownership.finish_eq
