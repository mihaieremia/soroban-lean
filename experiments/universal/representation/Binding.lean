import Machine
import Observed

namespace SorobanUniversal.Sequence.Represented
open LiveSchedule Joined Delivery
open srbl_Body.soroban_env_host.ledger_info
set_option linter.concreteInstances false

variable {S D : Type}

/-- An error handler may touch the heap or the remainder of HostImpl.
The borrow operation supplies the count visible to that handler. -/
abbrev Reporter (S D : Type) := LedgerBorrow.Callback LedgerInfo → World S →
  Err D × BudgetWriteback.Heap × S

def adapt (report : Reporter S D) : Bridge.Report (Resources × S) (Err D) :=
  fun event current =>
    let (e, heap, rest) := report event current
    (e, {current.rest.1 with heap := heap}, rest)

def read (r : Reporter S D) (s : Machine S) :=
  Bridge.read (adapt r) (project s)

theorem read_fixed (r : Reporter S D) (s : Machine S) :
    let out := read r s
    out.2.flag = (host s).flag ∧ out.2.ledger = (host s).ledger ∧
    out.2.rest.1.fuel = CallerFuel.counter s.caller ∧ Compatible s out.2 := by
  unfold read Bridge.read
  rw [LedgerBorrow.refinement]
  by_cases ok : LedgerBorrow.available (host s).flag <;>
    cases h : (host s).ledger <;> simp [ok, h, Compatible, project, adapt]

def getter (r : Reporter S D) : Step (Machine S) (Trap D) (Except (Err D) Bits) :=
  fun s =>
    let out := read r s
    (.ok (out.1.map (fun li => li.sequence_number.bv)), restore s out.2)

theorem getter_sim (r : Reporter S D) :
    Sim project (getter r) (Bridge.phase (adapt r)) := by
  intro s
  exact Prod.ext rfl (read_after_restore s _ (read_fixed r s).2.2.2)

theorem getter_frame (r : Reporter S D) (s : Machine S) :
    let t := (getter r s).2
    root t = root s ∧ ptr t = ptr s ∧ t.caller = s.caller ∧
    (host t).ledger = (host s).ledger ∧ (host t).flag = (host s).flag ∧
    (Live t ↔ Live s) ∧ (∀ p, p ≠ root s → t.hosts p = s.hosts p) := by
  obtain ⟨hr, hp, live, other, caller⟩ := restore_frame s (read r s).2
  obtain ⟨hf, hl, hv, _⟩ := read_fixed r s
  have sim := (getter_sim r s)
  have he : project (getter r s).2 = (read r s).2 := congrArg Prod.snd sim
  refine ⟨hr, hp, ?_, ?_, ?_, live, other⟩
  · rw [hv] at caller
    exact caller
  · exact (congrArg LedgerBorrow.Frame.ledger he).trans hl
  · exact (congrArg LedgerBorrow.Frame.flag he).trans hf

abbrev callerModel : srbl_Body.CallerModel := ⟨srbl_host30.soroban_wasmi.func.caller.Caller HostRef⟩
abbrev getterTypes (S D : Type) : srbl_Body.GetterTypes := ⟨Machine S, Err D⟩

/-- Instantiate the extracted getter and lookup with the actual represented
    caller, rather than an arbitrary token independent of the store. -/
theorem through [L : srbl_loan.Errors] [F : @srbl_loan.Factory L] (r : Reporter S D) (s : Machine S) :
    let run : Machine S → Except (Err D) LedgerInfo := fun m => (read r m).1
    @CallerProof.through callerModel (getterTypes S D) L F
        (@HostGetter.access (getterTypes S D) run) s s.caller =
      .ok (@HostGetter.outcome (getterTypes S D) (run s), .Ok s.caller,
        @CallerProof.restore callerModel L s.caller) :=
  @CallerProof.lookup callerModel (getterTypes S D) L F (fun m => (read r m).1) s s.caller

variable [L : srbl_loan.Errors] [F : @srbl_loan.Factory L]

/-- Supply the represented caller to the actual successful loan. -/
def loaned (s : Machine S) : Except (Trap D) Unit × Machine S :=
  (.ok (@Delivery.loan (Resources × S) D callerModel L F s.caller).val, s)

def callback (rp : Reporter S D) (x : Traced.Sites (Machine S) (Trap D) D)
    (cx : Conversion S (Trap D)) (raise : Raise (Machine S) D)
    (cleanup : Except (Trap D) Word → Machine S → Machine S) :
    Getter (Machine S) (Trap D) (Err D) where
  enter := Traced.step x.entry
  returnFuel := measure cx .settlement
  charge := measure cx .dispatch
  admit := fun _ => stop (.ok ())
  body := fun _ => getter rp
  traceReturn := Traced.step x.ret
  augment := fun r => stop (.ok r)
  checkReturn := fun _ => stop (.ok ())
  marshal := fun n => stop (.ok (.ok (SorobanLean.Host.Value.fromU32 n)))
  escalate := Delivery.escalate raise
  accessCaller := loaned
  refill := measure cx .replenish
  cleanup := cleanup

variable [C : srbl_Body.CallerModel]
    (ops : Validation.Operations (World S) (Err D))
    (trap : Aeneas.Std.core.convert.From (Trap D) (Err D))
    (rp : Reporter S D)
    (p : Getter (World S) (Trap D) (Err D))
    (x : Traced.Sites (Machine S) (Trap D) D) (y : Traced.Sites (World S) (Trap D) D)
    (cx : Conversion S (Trap D)) (cy : Convert S (Trap D))
    (rx : Raise (Machine S) D) (ry : Raise (World S) D)
    (release : Except (Trap D) Word → Machine S → Machine S)
    (token : World S → C.value)
    (entry : Traced.SiteSim project x.entry y.entry)
    (ret : Traced.SiteSim project x.ret y.ret)
    (convert : ∀ phase e s, ((cx phase e s).1, project (cx phase e s).2) = cy phase e (project s))
    (escalation : ∀ bits s, ((rx bits s).1, project (rx bits s).2) = ry bits (project s))
    (cleanup : ∀ r s, project (release r s) = p.cleanup r (project s))

include entry ret convert escalation cleanup

theorem duties :
    Duties project (callback rp x cx rx release)
      (Observed.actual ops trap (adapt rp) p y cy ry token) := by
  refine ⟨Traced.simulate project _ _ entry, meter_sim cx cy convert .settlement,
    meter_sim cx cy convert .dispatch, fun _ => Sim.stop _ _, fun _ => getter_sim rp,
    Traced.simulate project _ _ ret, ?_, ?_, ?_,
    Delivery.propagate _ rx ry escalation, ?_, meter_sim cx cy convert .replenish, cleanup⟩
  · intro r s; rfl
  · intro n s; rfl
  · intro n s; rfl
  · intro s; rfl

theorem invoke (s : Machine S) :
    let actual := callback rp x cx rx release
    let scheduled := Observed.actual ops trap (adapt rp) p y cy ry token
    let t := (actual.invoke () s).2
    let w := (scheduled.invoke () (project s)).2
    (actual.invoke () s).1 = (scheduled.invoke () (project s)).1 ∧ project t = w ∧
    (host t).ledger = w.ledger ∧ (host t).flag = w.flag ∧ ptr t = w.rest.1.ptr ∧
    t.budgets = w.rest.1.heap ∧ CallerFuel.counter t.caller = w.rest.1.fuel := by
  have sim := (duties ops trap rp p x y cx cy rx ry release token entry ret convert escalation cleanup).invoke () s
  have he := congrArg Prod.snd sim
  refine ⟨congrArg Prod.fst sim, he, ?_, ?_, ?_, ?_, ?_⟩
  all_goals dsimp only at he ⊢; rw [← he]; rfl

end SorobanUniversal.Sequence.Represented
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.read_fixed
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.getter_sim
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.getter_frame
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.through
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.duties
#emit_soroban_theorem_type SorobanUniversal.Sequence.Represented.invoke
