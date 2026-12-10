import Lean

open Lean Elab Command

namespace SorobanAudit

/-- The three standard Lean axioms permitted in audited definitions and proofs. -/
def allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]

structure State where
  visited : NameSet := {}
  axioms : Array Name := #[]

/-- Collects the axioms `c` depends on, sharing the visited set across calls. -/
partial def collect (env : Environment) (c : Name) : StateM State Unit := do
  if (← get).visited.contains c then return
  modify fun s => { s with visited := s.visited.insert c }
  let go (e : Expr) : StateM State Unit := e.getUsedConstants.forM (collect env)
  match env.find? c with
  | some (.axiomInfo _) => modify fun s => { s with axioms := s.axioms.push c }
  | some (.defnInfo v) => go v.type *> go v.value
  | some (.thmInfo v) => go v.type *> go v.value
  | some (.opaqueInfo v) => go v.type *> go v.value
  | some (.ctorInfo v) => go v.type
  | some (.recInfo v) => go v.type
  | some (.inductInfo v) => go v.type *> v.ctors.forM (collect env)
  | some (.quotInfo _) | none => pure ()

def checkDecls (label : MessageData) (decls : Array Name) : CommandElabM Unit := do
  let env ← getEnv
  let (_, s) := (decls.forM (collect env)).run {}
  let extra := s.axioms.filter fun a => !allowed.contains a
  unless extra.isEmpty do
    let mut bad : Array MessageData := #[]
    for n in decls do
      let (_, t) := (collect env n).run {}
      let ex := t.axioms.filter fun a => !allowed.contains a
      unless ex.isEmpty do bad := bad.push m!"{n} uses {ex}"
    throwError "{label}: declarations depend on non-standard axioms {extra}:\n{MessageData.joinSep bad.toList "\n"}"
  logInfo m!"{label}: {decls.size} declarations audited; axioms used: {s.axioms}"

private def isSystemModule (m : Name) : Bool :=
  [`Init, `Std, `Lean, `Lake, `Batteries].any (·.isPrefixOf m)

private def auditTheorem (name : Syntax) : CommandElabM TheoremVal := do
  let env ← getEnv
  let declaration := name.getId
  let some (.thmInfo theoremInfo) := env.find? declaration
    | throwErrorAt name "{declaration} is not a theorem in the imported environment"
  let (_, s) := (collect env declaration).run {}
  let unexpected := s.axioms.filter fun axiomName => !allowed.contains axiomName
  unless unexpected.isEmpty do
    throwErrorAt name "{declaration} depends on unsupported axioms {unexpected.toList}"
  return theoremInfo

/-- Verify that a named theorem exists and relies only on Lean's standard axioms. -/
elab "#audit_soroban_theorem " name:ident : command => do
  let _ ← auditTheorem name

/-- Audit a theorem declared by the current proof file, rather than an imported theorem. -/
elab "#audit_local_soroban_theorem " name:ident : command => do
  let env ← getEnv
  unless env.constants.map₂.contains name.getId do
    throwErrorAt name "{name.getId} is not declared in this proof file"
  let _ ← auditTheorem name

/-- Emit the elaborated theorem type for review tooling. The representation
depends on the pinned Lean version. It excludes the proof term. -/
elab "#emit_soroban_theorem_type " name:ident : command => do
  let info ← auditTheorem name
  let payload := Json.mkObj [("name", toJson name.getId.toString),
    ("type", toJson (reprStr info.type))]
  logInfo m!"SRBL_THEOREM_TYPE {payload.compress}"

/-- Verify that every declaration uses only standard axioms.
- `#assert_standard_axioms Lib`: audits all declarations in modules `Lib.*` and rejects
  unimported `.lean` files under `Lib/`.
- `#assert_standard_axioms`: audits all local declarations and all non-system imported
  declarations across all declaration kinds. -/
elab "#assert_standard_axioms" lib?:(ident)? : command => do
  let env ← getEnv
  let mods := env.header.moduleNames
  match lib? with
  | some lib =>
    let pfx := lib.getId
    let mut decls : Array Name := #[]
    for (n, _) in env.constants.map₁.toList do
      let some idx := env.getModuleIdxFor? n | continue
      unless pfx.isPrefixOf mods[idx.toNat]! do continue
      decls := decls.push n
    if decls.isEmpty then
      throwError "#assert_standard_axioms: no declaration found in modules {pfx}.*"
    let root : System.FilePath := (← getFileName)
    let dir := (root.parent.getD ".") / pfx.toString
    let mut orphans : Array Name := #[]
    if ← dir.isDir then
      for f in ← dir.walkDir do
        if f.extension == some "lean" then
          let rel := (f.withExtension "").components.drop (dir.components.length - 1)
          let m := rel.foldl Name.mkStr Name.anonymous
          unless mods.contains m do orphans := orphans.push m
    unless orphans.isEmpty do
      throwError "{pfx}: source files not imported from the library root: {orphans}"
    checkDecls m!"{pfx}" decls
  | none =>
    let mut decls : Array Name := #[]
    for (n, _) in env.constants.map₂.toList do
      decls := decls.push n
    for (n, _) in env.constants.map₁.toList do
      let some idx := env.getModuleIdxFor? n | continue
      if isSystemModule mods[idx.toNat]! then continue
      decls := decls.push n
    checkDecls m!"{env.header.mainModule}" decls

/-- Verify that every declaration defined in the current module depends only on
Lean's three standard axioms. -/
elab "#assert_module_standard_axioms" : command => do
  let env ← getEnv
  let mut decls : Array Name := #[]
  for (n, _) in env.constants.map₂.toList do
    decls := decls.push n
  if decls.isEmpty then
    throwError "#assert_module_standard_axioms: no local declaration found in module {env.header.mainModule}"
  checkDecls m!"{env.header.mainModule}" decls

end SorobanAudit
