import Lean
import SorobanLean.Host.LinkedArtifact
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

private def auditArtifact (artifact : Syntax) : CommandElabM Name := do
  let artifactName := artifact.getId
  let env ← getEnv
  let some (.defnInfo bytes) := env.find? artifactName
    | throwErrorAt artifact "{artifactName} is not a definition in the imported environment"
  unless bytes.type.isConstOf ``ByteArray do
    throwErrorAt artifact "{artifactName} must define a ByteArray"
  return artifactName

private def auditArtifactTheorem (name artifact : Syntax) : CommandElabM Expr := do
  let theoremInfo ← auditTheorem name
  let artifactName ← auditArtifact artifact
  let type := theoremInfo.type
  if let [target, _, property] := type.getAppArgs.toList then
    if type.getAppFn.isConstOf ``SorobanLean.Wasm.Artifact.Satisfies && target.isConstOf artifactName then
      return property
  throwErrorAt name "{name.getId} must prove Artifact.Satisfies for {artifactName}"

/-- An artifact theorem must directly certify the bytes named by the report. -/
elab "#audit_soroban_artifact_theorem " name:ident " for " artifact:ident : command => do
  let _ ← auditArtifactTheorem name artifact

/-- A source-to-Wasm theorem names the exact artifact and an extracted source root in its property. -/
elab "#audit_soroban_source_wasm_theorem " name:ident " for " artifact:ident
    " from " "[" roots:ident,* "]" : command => do
  let property ← auditArtifactTheorem name artifact
  let env ← getEnv
  let constants := property.getUsedConstantsAsSet
  let sources ← roots.getElems.toList.mapM fun root => do
    let source := root.getId
    let some (.defnInfo _) := env.find? source
      | throwErrorAt root.raw "{source} must be an extracted definition"
    return source
  unless sources.any constants.contains do
    throwErrorAt name "{name.getId} must mention a generated source root in its artifact property"

private def matchesArtifacts (expr : Expr) : List Name → Bool
  | [] => expr.isAppOfArity ``List.nil 1
  | name :: rest =>
    match expr.getAppArgs.toList with
    | [_, head, tail] =>
      expr.getAppFn.isConstOf ``List.cons && head.isConstOf name && matchesArtifacts tail rest
    | _ => false

/-- A linked theorem must directly certify every input in the report's declared order. -/
elab "#audit_soroban_linked_artifact_theorem " name:ident " for " "[" artifacts:ident,* "]" :
    command => do
  let theoremInfo ← auditTheorem name
  let artifactNames ← artifacts.getElems.toList.mapM (fun artifact => auditArtifact artifact.raw)
  if artifactNames.length < 2 || artifactNames.eraseDups.length != artifactNames.length then
    throwErrorAt name "expected at least two distinct linked artifact definitions"
  let type := theoremInfo.type
  let hasExpectedType := match type.getAppArgs.toList with
    | [targets, _, _] =>
      type.getAppFn.isConstOf ``SorobanLean.Host.LinkedArtifact.Satisfies &&
        matchesArtifacts targets artifactNames
    | _ => false
  unless hasExpectedType do
    throwErrorAt name "{name.getId} must prove LinkedArtifact.Satisfies for {artifactNames}"
