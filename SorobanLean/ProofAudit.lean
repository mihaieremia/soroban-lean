import Lean
import SorobanLean.Host.LinkedArtifact
import SorobanLean.Production.Correspondence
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

private def productionBindingName (target : Syntax) (protocol : Nat) : CommandElabM Name := do
  let [surface, operation] := target.isStrLit?.getD "" |>.splitOn ":"
    | throwErrorAt target "expected an inventory target <surface>:<name>"
  let category ← match surface with
    | "entry" => pure "Entry"
    | "host" => pure "Host"
    | "sac" => pure "Sac"
    | "wasm" => pure "Wasm"
    | _ => throwErrorAt target "unknown production surface {surface}"
  return `SorobanLean.Production |>.str s!"Protocol{protocol}" |>.str category |>.str operation

/-- A registry entry proves the closed correspondence statement for a binding
whose name is independently fixed by the protocol and inventory target. -/
elab "#audit_soroban_production_theorem " name:ident " for " target:str " at "
    protocol:num " host " host:str " wasmi " wasmi:str " wasmparser " wasmparser:str : command => do
  let theoremInfo ← auditTheorem name
  let bindingName ← productionBindingName target protocol.getNat
  let type := theoremInfo.type
  let rightStatement := match type.getAppArgs.toList with
    | [_, _, binding] => type.getAppFn.isConstOf ``SorobanLean.Production.Corresponds &&
        binding.isConstOf bindingName
    | _ => false
  unless rightStatement do
    throwErrorAt name "{name.getId} must prove closed Production.Corresponds for {bindingName}"
  let env ← getEnv
  let some (.defnInfo binding) := env.find? bindingName
    | throwErrorAt name "{bindingName} must be a reviewed production binding definition"
  let pinned ← liftTermElabM do
    let expected ← Term.elabType (← `(SorobanLean.Production.Binding
      ⟨$(quote protocol.getNat), $host, $wasmi, $wasmparser⟩ $target))
    Meta.isDefEq binding.type expected
  unless pinned do
    throwErrorAt name "{bindingName} must use the exact inventory target and release pin"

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

private def auditSourceRoots (name : Syntax) (property : Expr) (roots : List Syntax) :
    CommandElabM Unit := do
  let env ← getEnv
  let constants := property.getUsedConstantsAsSet
  let sources ← roots.mapM fun root => do
    let source := root.getId
    let some (.defnInfo _) := env.find? source
      | throwErrorAt root "{source} must be an extracted definition"
    return source
  unless sources.any constants.contains do
    throwErrorAt name "{name.getId} must mention a generated source root in its artifact property"

/-- A source-to-Wasm theorem names the exact artifact and an extracted source root in its property. -/
elab "#audit_soroban_source_wasm_theorem " name:ident " for " artifact:ident
    " from " "[" roots:ident,* "]" : command => do
  let property ← auditArtifactTheorem name artifact
  auditSourceRoots name property (roots.getElems.toList.map (·.raw))

private def matchesArtifacts (expr : Expr) : List Name → Bool
  | [] => expr.isAppOfArity ``List.nil 1
  | name :: rest =>
    match expr.getAppArgs.toList with
    | [_, head, tail] =>
      expr.getAppFn.isConstOf ``List.cons && head.isConstOf name && matchesArtifacts tail rest
    | _ => false

private def auditLinkedArtifactTheorem (name : Syntax) (artifacts : List Syntax) :
    CommandElabM Expr := do
  let theoremInfo ← auditTheorem name
  let artifactNames ← artifacts.mapM auditArtifact
  if artifactNames.length < 2 || artifactNames.eraseDups.length != artifactNames.length then
    throwErrorAt name "expected at least two distinct linked artifact definitions"
  let type := theoremInfo.type
  if let [targets, _, property] := type.getAppArgs.toList then
    if type.getAppFn.isConstOf ``SorobanLean.Host.LinkedArtifact.Satisfies &&
        matchesArtifacts targets artifactNames then
      return property
  throwErrorAt name "{name.getId} must prove LinkedArtifact.Satisfies for {artifactNames}"

/-- A linked theorem must directly certify every input in the report's declared order. -/
elab "#audit_soroban_linked_artifact_theorem " name:ident " for " "[" artifacts:ident,* "]" :
    command => do
  let _ ← auditLinkedArtifactTheorem name (artifacts.getElems.toList.map (·.raw))

/-- A linked source theorem certifies the ordered artifacts and names an extracted source root. -/
elab "#audit_soroban_linked_source_wasm_theorem " name:ident " for " "[" artifacts:ident,* "]"
    " from " "[" roots:ident,* "]" : command => do
  let property ← auditLinkedArtifactTheorem name (artifacts.getElems.toList.map (·.raw))
  auditSourceRoots name property (roots.getElems.toList.map (·.raw))
