import Guest
import DebugGate
import EventPushProof
import ChargeError

namespace SorobanUniversal.Sequence.Writes
open Failure.Diagnostic BudgetWriteback
variable {H A R D : Type}

structure Log (A R : Type) where
  level : BitVec 64
  debug : Bool
  flag : BitVec 64
  saved : List Bool
  contract : Option (BitVec 256)
  entries : List (EventPush.Entry A)
  rest : R

abbrev Payload (A R : Type) := Heap × Option (BitVec 256) × List (EventPush.Entry A) × R
abbrev Work (A R : Type) := Stage → Payload A R → Bool × Payload A R
abbrev State (H A R : Type) := DebugGate.Frame H (Payload A R)

def unpack (s : Mutable H (Log A R)) : State H A R :=
  let v := s.2.2
  ⟨s.2.1, v.level, v.debug, v.flag, v.saved, s.1, v.contract, v.entries, v.rest⟩

def pack (s : State H A R) : Mutable H (Log A R) :=
  (s.rest.1, s.trace, ⟨s.levelFlag, s.isDebug, s.eventFlag, s.saved,
    s.rest.2.1, s.rest.2.2.1, s.rest.2.2.2⟩)

def journal (p : Nat) (s : Payload A R) : EventPush.State R A :=
  ⟨s.1, p, s.2.1, s.2.2.1, s.2.2.2⟩

def payload (s : EventPush.State R A) : Payload A R :=
  (s.heap, s.contractId, s.events, s.rest)

def insert (p : Nat) (e : Escalation.DiagnosticEvent) (s : Payload A R) :=
  payload (EventPush.push e (journal p s))

def work (p : Nat) (k : Work A R) : Work A R := fun a s =>
  let other := fun z v => (k z (payload v)).map id (journal p)
  (EventPush.stage other a (journal p s)).map id payload

def shadow (p : Nat) : DebugGate.Shadow (Payload A R) :=
  DebugGate.embedded (fun _ => p) Prod.fst (fun s h => (h, s.2))

def gate (p : Nat) (k : Work A R) : Escalation.Hooks (State H A R) :=
  DebugGate.hooks (shadow p) (work p k) (fun s => s.2.1) (insert p)

def transport (step : State H A R → Bool × State H A R) (s : Mutable H (Log A R)) :=
  (step (unpack s)).map id pack

def diagnostic (p : Nat) (k : Work A R) : Escalation.Hooks (Mutable H (Log A R)) :=
  let h := gate (H := H) p k
  { ops := {
      debug := transport h.ops.debug
      restore := pack ∘ h.ops.restore ∘ unpack
      borrowEvents := transport h.ops.borrowEvents
      releaseEvents := pack ∘ h.ops.releaseEvents ∘ unpack
      stage := fun a => transport (h.ops.stage a) }
    sampled := h.sampled ∘ unpack
    pushEvent := fun e => pack ∘ h.pushEvent e ∘ unpack }

theorem transport_exact (p : Nat) (k : Work A R) :
    Escalation.Compatible (unpack (H := H)) (diagnostic p k) (gate p k) :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
   fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl⟩

theorem cleanup (p : Nat) (k : Work A R) (bits : Aeneas.Std.U64) (msg : String)
    (s : Mutable H (Log A R)) :
    DebugGate.view (unpack (Escalation.effect (diagnostic p k) bits msg s).2) =
      DebugGate.view (unpack s) := by
  refine Eq.trans (congrArg DebugGate.view (congrArg Prod.snd (Escalation.effect_map (transport_exact p k) bits msg s))) ?_
  exact (DebugGate.cleanup (shadow p) (work p k) (fun v => v.2.1) (insert p) bits msg (unpack s)).1

end SorobanUniversal.Sequence.Writes
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Writes.transport_exact
#emit_soroban_theorem_type SorobanUniversal.Sequence.Writes.cleanup
