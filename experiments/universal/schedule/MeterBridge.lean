import Aligned
import TraceBridge

namespace SorobanUniversal.Sequence.Metered
open Aeneas Aeneas.Std srbl_host30 ProductionFlow ProductionMeter
open soroban_env_host.budget soroban_wasmi.store soroban_env_host.vm.fuel_refillable
open stellar_xdr.generated.contract_cost_type

inductive Phase where
  | settlement | dispatch | replenish

structure Input where
  budget : Budget
  fuel : Fuel
  disabled : Option Xdr

abbrev Output := Status × Fuel × BudgetImpl

/-- Mutable writeback witness. It is not a claim about a hidden Rc's contents. -/
def update (b : Budget) (ty : ContractCostType) (n : U64) : BudgetImpl :=
  if b.available then (ProductionMeter.charge b.snapshot ty n).2 else b.snapshot

def rawUpdate (b : Budget) (ty : ContractCostType) (n : U64) : Result BudgetImpl := do
  if b.available then
    let pair ← b.snapshot.charge ty n none
    Result.ok pair.2
  else Result.ok b.snapshot

theorem updates (b : Budget) (ty : ContractCostType) (n : U64) :
    rawUpdate b ty n = .ok (update b ty n) := by
  cases h : b.available <;> simp [rawUpdate, h, charge_refines, bind_ok, update]

def raw (base : Methods) (i : Input) : Phase → Result Output
  | .settlement => do
    let res ← FuelRefillable.return_fuel_to_host.default (methods base i.disabled) i.fuel i.budget
    let next ← match i.disabled with
      | some _ => Result.ok i.budget.snapshot
      | none => rawUpdate i.budget .WasmInsnExec (used i.fuel)
    Result.ok (res.1, res.2, next)
  | .dispatch => do
    let res ← i.budget.charge .DispatchHostFunction none
    let next ← rawUpdate i.budget .DispatchHostFunction 1#u64
    Result.ok (res, i.fuel, next)
  | .replenish => do
    let res ← FuelRefillable.add_fuel_to_vm.default (methods base i.disabled) i.fuel i.budget
    Result.ok (res.1, res.2, i.budget.snapshot)

def outcome (i : Input) : Phase → Output
  | .settlement =>
    let res := refund i.budget i.disabled i.fuel
    (res.1, res.2, if i.disabled.isSome then i.budget.snapshot
      else update i.budget .WasmInsnExec (used i.fuel))
  | .dispatch =>
    (debit i.budget .DispatchHostFunction 1#u64, i.fuel,
      update i.budget .DispatchHostFunction 1#u64)
  | .replenish =>
    let res := refill i.budget i.disabled i.fuel
    (res.1, res.2, i.budget.snapshot)

theorem extracted (base : Methods) (i : Input) (p : Phase) :
    raw base i p = .ok (outcome i p) := by
  cases p <;> cases h : i.disabled <;>
    simp only [raw, ProductionFlow.returned, single, supplied, outcome, h, updates, bind_ok] <;> rfl

variable {P M E D S T : Type}

/-- Runtime boundary for the snapshot, live writeback and propagation
of errors. The frame adapters must commit retained changes even on errors. -/
structure Access (P E : Type) where
  load : Phase → P → Input
  commit : Phase → Output → Step P E Unit

def step (a : Access P E) (p : Phase) : Step P E Unit :=
  fun s => a.commit p (outcome (a.load p s) p) s

theorem computed (base : Methods) (a : Access P E) (p : Phase) (s : P) :
    ∃ out, raw base (a.load p s) p = .ok out ∧ step a p s = a.commit p out s :=
  ⟨_, extracted _ _ _, rfl⟩

structure Related (π : P → M) (x : Access P E) (y : Access M E) : Prop where
  load : ∀ p s, x.load p s = y.load p (π s)
  commit : ∀ p s,
    let out := outcome (x.load p s) p
    ((x.commit p out s).1, π (x.commit p out s).2) = y.commit p out (π s)

theorem simulate (π : P → M) (x : Access P E) (y : Access M E)
    (h : Related π x y) (p : Phase) : Sim π (step x p) (step y p) := by
  intro s
  unfold step
  rw [← h.load p s]
  exact h.commit p s

open Bridge Joined

def production (a : Access P E) (p : Getter P E (Err D)) : Getter P E (Err D) :=
  {p with
    returnFuel := step a .settlement
    charge := step a .dispatch
    refill := step a .replenish}

def model (a : Access M E) (c : Context M E (Err D)) : Context M E (Err D) :=
  {c with
    returnFuel := step a .settlement
    charge := step a .dispatch
    refill := step a .replenish}

theorem compose (ops : Validation.Operations (State S) (Err D))
    (trap : core.convert.From E (Err D)) (π : S → T)
    (rp : Report S (Err D)) (rm : Report T (Err D))
    (diag : ReportSim π rp rm) (c : Context (State T) E (Err D))
    (p : Getter (State S) E (Err D))
    (x : Traced.Sites (State S) E D) (y : Traced.Sites (State T) E D)
    (entry : Traced.SiteSim (project π) x.entry y.entry)
    (ret : Traced.SiteSim (project π) x.ret y.ret)
    (a : Access (State S) E) (b : Access (State T) E)
    (meter : Related (project π) a b)
    (esc : ∀ h, Sim (project π) (p.escalate h) (c.escalate h))
    (caller : Sim (project π) p.accessCaller c.accessCaller)
    (cleanup : ∀ r s, project π (p.cleanup r s) = c.cleanup r (project π s)) :
    let actual := install (Checked.phases ops trap (Traced.traced x (production a p))) rp
    let m := context rm (normal (Checked.model (Traced.tracedModel y (model b c))))
    Sim (project π) (actual.invoke ()) (m.phases.invoke ()) ∧
    ∀ s w, (actual.invoke () s).1 = .ok w →
      ∃ n, SorobanLean.Host.LedgerContext.getLedgerSequence
        (m.ledger (Traced.atRead m (project π s))) = .ok n ∧ w = SorobanLean.Host.Value.fromU32 n :=
  Traced.compose ops trap π rp rm diag (model b c) (production a p) x y entry ret
    ⟨simulate _ _ _ meter .settlement, simulate _ _ _ meter .dispatch,
      esc, caller, simulate _ _ _ meter .replenish, cleanup⟩

end SorobanUniversal.Sequence.Metered
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Metered.updates
#emit_soroban_theorem_type SorobanUniversal.Sequence.Metered.extracted
#emit_soroban_theorem_type SorobanUniversal.Sequence.Metered.computed
#emit_soroban_theorem_type SorobanUniversal.Sequence.Metered.simulate
#emit_soroban_theorem_type SorobanUniversal.Sequence.Metered.compose
