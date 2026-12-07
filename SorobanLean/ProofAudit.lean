import Lean

open Lean Elab Command

private def standardAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

private def auditTheorem (name : Syntax) : CommandElabM TheoremVal := do
  let env ← getEnv
  let declaration := name.getId
  let some (.thmInfo theoremInfo) := env.find? declaration
    | throwErrorAt name "{declaration} is not a theorem in the imported environment"
  let axioms ← Lean.collectAxioms declaration
  let unexpected := axioms.filter fun axiomName => !standardAxioms.contains axiomName
  unless unexpected.isEmpty do
    throwErrorAt name "{declaration} depends on unsupported axioms {unexpected.toList}"
  return theoremInfo

/-- Verify that a named theorem exists and relies only on Lean's standard axioms. -/
elab "#audit_soroban_theorem " name:ident : command => do
  let _ ← auditTheorem name

/-- Verify that every theorem in the current environment uses only standard axioms. -/
elab "#assert_standard_axioms" : command => do
  let env ← getEnv
  for (name, cinfo) in env.constants.toList do
    if let .thmInfo _ := cinfo then
      let axioms ← Lean.collectAxioms name
      let unexpected := axioms.filter fun axiomName => !standardAxioms.contains axiomName
      unless unexpected.isEmpty do
        throwError "{name} depends on non-standard axioms: {unexpected.toList}"
