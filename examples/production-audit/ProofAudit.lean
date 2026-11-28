import SorobanLean.ProofAudit

namespace SorobanLean.Production.Protocol30.Host

private abbrev FixtureBinding :=
  Binding ⟨30, "fixture-host", "fixture-engine", "fixture-parser"⟩ "host:auditFixture"

private def run (input state : Nat) : Nat × Nat := (input, state)

def auditFixture : FixtureBinding := .functional _ _ id run run

theorem complete : Corresponds auditFixture := by
  exact (functional_corresponds_iff _ _ id run run).2 ⟨⟨(0, 0)⟩, fun _ _ => rfl⟩

theorem conditional (_ : True) : Corresponds auditFixture := complete

theorem modelOnly : True := trivial

private def impossibleInitial : FixtureBinding := {auditFixture with initial := fun _ _ _ => False}

example : ¬ Corresponds impossibleInitial := by
  intro claim
  obtain ⟨_, impossible⟩ := claim.2.1 (0 : Nat) (0 : Nat)
  exact impossible

private def missingModel : FixtureBinding := {auditFixture with model := fun _ _ _ _ => False}

example : ¬ Corresponds missingModel := by
  intro claim
  have steps := claim.2.2 (0 : Nat) (0 : Nat) (0 : Nat) rfl
  obtain ⟨_, impossible, _⟩ := steps.2.1 (0 : Nat) (0 : Nat) rfl
  exact impossible

private def missingNative : FixtureBinding := {auditFixture with native := fun _ _ _ _ => False}

example : ¬ Corresponds missingNative := by
  intro claim
  obtain ⟨_, _, impossible⟩ := (claim.2.2 (0 : Nat) (0 : Nat) (0 : Nat) rfl).1
  exact impossible

private def extraModelOutcomes : FixtureBinding := {auditFixture with model := fun _ _ _ _ => True}

example : ¬ Corresponds extraModelOutcomes := by
  intro claim
  have steps := claim.2.2 (0 : Nat) (0 : Nat) (0 : Nat) rfl
  obtain ⟨_, impossible, _⟩ := steps.2.2 (1 : Nat) (0 : Nat) trivial
  have wrong : (0 : Nat) = 1 := congrArg Prod.fst impossible
  contradiction

end SorobanLean.Production.Protocol30.Host

#audit_soroban_production_theorem SorobanLean.Production.Protocol30.Host.complete
  for "host:auditFixture" at 30 host "fixture-host" wasmi "fixture-engine" wasmparser "fixture-parser"

#audit_soroban_theorem SorobanLean.Production.Protocol30.Host.modelOnly

/--
error: SorobanLean.Production.Protocol30.Host.modelOnly must prove closed Production.Corresponds for SorobanLean.Production.Protocol30.Host.auditFixture
-/
#guard_msgs in
#audit_soroban_production_theorem SorobanLean.Production.Protocol30.Host.modelOnly
  for "host:auditFixture" at 30 host "fixture-host" wasmi "fixture-engine" wasmparser "fixture-parser"

/--
error: SorobanLean.Production.Protocol30.Host.conditional must prove closed Production.Corresponds for SorobanLean.Production.Protocol30.Host.auditFixture
-/
#guard_msgs in
#audit_soroban_production_theorem SorobanLean.Production.Protocol30.Host.conditional
  for "host:auditFixture" at 30 host "fixture-host" wasmi "fixture-engine" wasmparser "fixture-parser"

/--
error: SorobanLean.Production.Protocol30.Host.complete must prove closed Production.Corresponds for SorobanLean.Production.Protocol30.Host.otherFixture
-/
#guard_msgs in
#audit_soroban_production_theorem SorobanLean.Production.Protocol30.Host.complete
  for "host:otherFixture" at 30 host "fixture-host" wasmi "fixture-engine" wasmparser "fixture-parser"

/--
error: SorobanLean.Production.Protocol30.Host.auditFixture must use the exact inventory target and release pin
-/
#guard_msgs in
#audit_soroban_production_theorem SorobanLean.Production.Protocol30.Host.complete
  for "host:auditFixture" at 30 host "fixture-host" wasmi "other-engine" wasmparser "fixture-parser"
