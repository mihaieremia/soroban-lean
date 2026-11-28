import Lean

open Lean Elab Command

/-- Coverage entries must name checked theorems whose dependencies are allowed by the project. -/
elab "#audit_soroban_theorem " name:ident : command => do
  let env ← getEnv
  let declaration := name.getId
  let some (.thmInfo _) := env.find? declaration
    | throwErrorAt name "{declaration} is not a theorem in the imported environment"
  let axioms ← Lean.collectAxioms declaration
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
  unless unexpected.isEmpty do
    throwErrorAt name "{declaration} depends on unsupported axioms {unexpected.toList}"
