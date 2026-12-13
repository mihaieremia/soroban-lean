import EndToEnd

namespace SorobanUniversal.Sequence.Writes
open LiveSchedule Dataflow Joined TraceCells

abbrev Mutable (H S : Type) := BudgetWriteback.Heap × Cells H × S
abbrev Rest (H S : Type) := Resources × Cells H × S
abbrev Visible (H S : Type) := Bridge.State (Mutable H S)
variable {S H D A : Type}

def get (s : Rest H S) : Mutable H S := (s.1.heap, s.2)
def set (r : Resources) (v : Mutable H S) : Rest H S := ({r with heap := v.1}, v.2)

def restoreState (r : Resources) (v : Visible H S) : W H S :=
  ⟨v.flag, v.ledger, set r v.rest⟩

def updateRest (f : Mutable H S → Mutable H S) (s : Rest H S) :=
  set s.1 (f (get s))

def stage (f : Mutable H S → A × Mutable H S) (s : Rest H S) :=
  (f (get s)).map id (set s.1)

def liftHooks (h : Escalation.Hooks (Mutable H S)) : Escalation.Hooks (Rest H S) where
  ops := {
    debug := stage h.ops.debug
    restore := updateRest h.ops.restore
    borrowEvents := stage h.ops.borrowEvents
    releaseEvents := updateRest h.ops.releaseEvents
    stage := fun k => stage (h.ops.stage k) }
  sampled := fun s => h.sampled (get s)
  pushEvent := fun e => updateRest (h.pushEvent e)

theorem respect (r : Resources) (h : Escalation.Hooks (Mutable H S)) :
    Escalation.Compatible (set r) h (liftHooks h) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
    fun _ => rfl, fun _ _ => rfl⟩

theorem effect (h : Escalation.Hooks (Mutable H S)) (bits : Aeneas.Std.U64)
    (msg : String) (s : Rest H S) :
    (Escalation.effect (liftHooks h) bits msg s).2 =
      set s.1 (Escalation.effect h bits msg (get s)).2 :=
  (congrArg Prod.snd (Escalation.effect_map (respect s.1 h) bits msg (get s))).symm

/-- External operations see the current state. Their updates cannot
    replace the Store configuration, caller fuel or host Budget Rc. -/
structure Effects (H S D : Type) where
  diagnostic : W H S → Aeneas.Std.U64 → String → Escalation.Hooks (Mutable H S)
  charge : Metered.Phase → ProductionFlow.Xdr → W H S → Err D × Mutable H S
  invoke : H → Lifecycle.Event Bits (Err D) → BitVec 64 → W H S → Lifecycle.Reply (Err D) (Visible H S)
  busy : String → String → String → BitVec 64 → W H S → Err D × BitVec 64 × Visible H S
  lookupTrap : Word → Delivery.Trap D
  badSignature : Delivery.Trap D

variable (f : Effects H S D)

def callbacks : Methods H S D where
  invoke h e flag s :=
    let x := f.invoke h e flag s
    ⟨x.result, x.flag, restoreState s.rest.1 x.rest, x.positive⟩
  report kind code msg flag s :=
    let x := f.busy kind code msg flag s
    (x.1, x.2.1, restoreState s.rest.1 x.2.2)

def inputs : Dependencies H S D where
  diagnostics w bits msg := liftHooks (f.diagnostic w bits msg)
  hooks := callbacks f
  convert p e s :=
    let out := f.charge p e s
    (out.1, {s with rest := set s.rest.1 out.2})
  lookupTrap := f.lookupTrap
  badSignature := f.badSignature

def fixed (w : W H S) := (w.rest.1.ptr, w.rest.1.disabled, w.rest.1.fuel)

theorem helper_preserves (req : Request D) (w : W H S) :
    fixed (helper (callbacks f) req w).2 = fixed w := by
  cases req <;>
    simp only [helper, Lifecycle.call_exact, Lifecycle.return_exact, Lifecycle.run]
  all_goals split
  all_goals try split
  all_goals rfl

theorem raise_preserves (e : Aeneas.Std.U64) (w : W H S) :
    fixed ((inputs f).inputs.raise e w).2 = fixed w := by
  simp only [Dependencies.inputs, inputs, Escalation.raiseTrap, Escalation.construct, effect]
  rfl

end SorobanUniversal.Sequence.Writes
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Writes.respect
#emit_soroban_theorem_type SorobanUniversal.Sequence.Writes.effect
#emit_soroban_theorem_type SorobanUniversal.Sequence.Writes.helper_preserves
#emit_soroban_theorem_type SorobanUniversal.Sequence.Writes.raise_preserves
