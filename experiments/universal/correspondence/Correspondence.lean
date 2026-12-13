import Integrated
import Identity
import Lifetime

namespace SorobanUniversal.Sequence.Correspondence
open Dataflow Joined Delivery TraceCells LiveSchedule Represented
set_option linter.concreteInstances false

variable {H S T D : Type}
abbrev M (H S : Type) := Machine (Cells H × S)

structure External (H S D : Type) where
  report : Reporter (Cells H × S) D
  sites : Traced.Sites (M H S) (Trap D) D
  chargeError : Conversion (Cells H × S) (Trap D)
  escalate : Raise (M H S) D
  cleanup : Except (Trap D) Word → M H S → M H S

structure Related (x : External H S D) (i : Dependencies H S D)
    (p : Getter (W H S) (Trap D) (Err D)) : Prop where
  report : adapt x.report = i.inputs.report
  entry : Traced.SiteSim project x.sites.entry (hooks i.hooks).sites.entry
  ret : Traced.SiteSim project x.sites.ret (hooks i.hooks).sites.ret
  chargeError : ∀ phase e s, ((x.chargeError phase e s).1, project (x.chargeError phase e s).2) =
    convert i.inputs phase e (project s)
  escalate : ∀ bits s, ((x.escalate bits s).1, project (x.escalate bits s).2) =
    i.inputs.raise bits (project s)
  cleanup : ∀ r s, project (x.cleanup r s) = p.cleanup r (project s)

variable [L : srbl_loan.Errors] [F : @srbl_loan.Factory L]
    (check : Validation.Operations (W H S) (Err D))
    (trap : Aeneas.Std.core.convert.From (Trap D) (Err D))
    (x : External H S D) (i : Dependencies H S D)
    (p : Getter (W H S) (Trap D) (Err D)) (rel : Related x i p)

local instance : srbl_Body.CallerModel := ⟨Caller⟩

def machine := (callback x.report x.sites x.chargeError x.escalate x.cleanup).invoke ()

include check trap rel

theorem dispatch (s : M H S) :
    let actual := machine x s
    let caller := fuelCaller s .settlement
    let projected := runtime i caller p.cleanup (project s)
    (actual.1, project actual.2) = projected := by
  let c := fuelCaller s .settlement
  let token : W H S → Caller := fun w => CallerFuel.put c w.rest.1.fuel
  have sim := (duties check trap x.report p x.sites (hooks i.hooks).sites
    x.chargeError (convert i.inputs) x.escalate i.inputs.raise x.cleanup token
    rel.entry rel.ret rel.chargeError rel.escalate rel.cleanup).invoke () s
  rw [rel.report] at sim
  change _ = runtime i c p.cleanup (project s)
  unfold runtime
  rw [← Dataflow.result i.inputs check trap p token c]
  exact sim

theorem compose (π : S → T) (j : Dependencies H T D)
    (diag : Escalation.Related (keep (map π)) i.diagnostics j.diagnostics)
    (ctx : Context (W H T) (Trap D) (Err D))
    (call : ∀ req, Sim (Bridge.project (keep (map π))) (helper i.hooks req) (helper j.hooks req))
    (err : ∀ phase e w, ((i.convert phase e w).1, Bridge.project (keep (map π)) (i.convert phase e w).2) =
      j.convert phase e (Bridge.project (keep (map π)) w))
    (clean : ∀ outcome w, Bridge.project (keep (map π)) (p.cleanup outcome w) =
      ctx.cleanup outcome (Bridge.project (keep (map π)) w))
    (s : M H S) :
    let actual := machine x s
    let model := reference j ctx
    let state := Bridge.project (keep (map π)) (project s)
    (actual.1, Bridge.project (keep (map π)) (project actual.2)) = model.phases.invoke () state ∧
    ∀ w, actual.1 = .ok w →
      ∃ n, SorobanLean.Host.LedgerContext.getLedgerSequence (model.ledger (Traced.atRead model state)) = .ok n ∧
        w = SorobanLean.Host.Value.fromU32 n := by
  have eq := dispatch check trap x i p rel s
  obtain ⟨sim, success⟩ := Dataflow.compose check trap π i j diag ctx p call err (fuelCaller s .settlement) clean
  constructor
  · have h := sim (project s)
    rw [← eq] at h
    exact h
  · intro w hw
    exact success (project s) w (by rw [← eq]; exact hw)

/-- Use preservation of the live allocation to discharge the drop
    precondition on both successful returns and traps. -/
theorem balanced_dispatch (s : M H S) (live : Live s)
    (room : s.hostStrong (root s) ≠ 0xffffffffffffffff)
    (entry : ∀ a, Preserves identityOf (Traced.step x.sites.entry a))
    (ret : ∀ a, Preserves identityOf (Traced.step x.sites.ret a))
    (charge : ∀ phase e s, identityOf (x.chargeError phase e s).2 = identityOf s)
    (raise : ∀ bits s, identityOf (x.escalate bits s).2 = identityOf s)
    (clean : ∀ r s, identityOf (x.cleanup r s) = identityOf s) :
    let ptr := root s
    let count := s.hostStrong ptr
    ∃ n, retain count = some n ∧
      let out := machine x (putCount s ptr n)
      let final := putCount out.2 ptr count
      releaseFast (out.2.hostStrong ptr) = some count ∧
      final.hostStrong ptr = count ∧
      (out.1, project final) = runtime i (fuelCaller s .settlement) p.cleanup (project s) := by
  have good := (Represented.normal (s.hostStrong (root s))).mpr ⟨live.1, room⟩
  cases h : retain (s.hostStrong (root s)) with
  | none => rw [h] at good; contradiction
  | some n =>
    let start := putCount s (root s) n
    have unchanged : identityOf (machine x start).2 = identityOf start :=
      allocation_frame x.report x.sites x.chargeError x.escalate x.cleanup entry ret charge raise clean start
    have hr := congrArg Prod.fst unchanged
    have hc := congrArg (fun z => z.2.2.1) unchanged
    change root (machine x start).2 = root s at hr
    change (machine x start).2.hostStrong (root (machine x start).2) = start.hostStrong (root s) at hc
    rw [hr] at hc
    have held : (machine x start).2.hostStrong (root s) = n := by
      rw [hc]
      simp [start, putCount]
    have b := balanced s _ n h held
    exact ⟨n, h, b.1, b.2.1, dispatch check trap x i p rel start⟩

end SorobanUniversal.Sequence.Correspondence
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Correspondence.dispatch
#emit_soroban_theorem_type SorobanUniversal.Sequence.Correspondence.compose
#emit_soroban_theorem_type SorobanUniversal.Sequence.Correspondence.balanced_dispatch
