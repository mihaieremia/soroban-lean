import Lean
import SorobanLean.Wasm.Artifact

open Lean Elab Command

private def auditTheorem (name : Syntax) : CommandElabM TheoremVal := do
  let env ← getEnv
  let declaration := name.getId
  let some (.thmInfo theoremInfo) := env.find? declaration
    | throwErrorAt name "{declaration} is not a theorem in the imported environment"
  let axioms ← Lean.collectAxioms declaration
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  let unexpected := axioms.filter fun axiomName => !allowed.contains axiomName
  unless unexpected.isEmpty do
    throwErrorAt name "{declaration} depends on unsupported axioms {unexpected.toList}"
  return theoremInfo

/-- Coverage entries must name checked theorems whose dependencies are allowed by the project. -/
elab "#audit_soroban_theorem " name:ident : command => do
  let _ ← auditTheorem name

/-- An artifact theorem must directly certify the bytes named by the report. -/
elab "#audit_soroban_artifact_theorem " name:ident " for " artifact:ident : command => do
  let theoremInfo ← auditTheorem name
  let artifactName := artifact.getId
  let env ← getEnv
  let some (.defnInfo bytes) := env.find? artifactName
    | throwErrorAt artifact "{artifactName} is not a definition in the imported environment"
  unless bytes.type.isConstOf ``ByteArray do
    throwErrorAt artifact "{artifactName} must define a ByteArray"
  let type := theoremInfo.type
  match type.getAppArgs.toList with
  | [target, _, _] =>
    unless type.getAppFn.isConstOf ``SorobanLean.Wasm.Artifact.Satisfies &&
        target.isConstOf artifactName do
      throwErrorAt name "{name.getId} must prove Artifact.Satisfies for {artifactName}"
  | _ => throwErrorAt name "{name.getId} must prove Artifact.Satisfies for {artifactName}"
