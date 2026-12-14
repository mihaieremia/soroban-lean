import Aeneas

/-! # Transporting proofs across per-crate duplicate extractions

Charon names items after their crate, so shared source compiled into several extraction crates
yields distinct copies (`rates_aeneas.common.mul_div`, `pool_aeneas.common.mul_div`). A proof
module about one copy says nothing about the others.

```lean
transport_theorems RatesAeneas.Proofs.Curve with
  rates_aeneas => pool_aeneas, RatesAeneas.Proofs => PoolAeneas.Proofs
```

copies every declaration of the (imported) module `RatesAeneas.Proofs.Curve`. Each rule
`src => dst` renames by prefix, first matching rule wins, both the copied declarations' own names
and every constant they mention. References into the source crate therefore point at the target
crate's own extracted definitions, types, constructors and `match_` auxiliaries, and references
between transported lemmas point at the transported copies. Equation lemmas the copies need
(`f.eq_1`, `f.eq_def`) are realised for the target definitions on demand. `@[simp]` and `@[step]`
are re-applied, and reducibility is copied for definitions. Structure declarations are rebuilt as
kernel-checked inductives; their constructor, recursor, projections,
`casesOn`/`recOn`/`noConfusion` helpers and structure metadata are transported with them.

Nothing about the renaming is trusted. Every copy is re-checked by the kernel against the target
crate's definitions, so if the two extractions differ, transport fails with an error naming the
first declaration that does not check. Internal declarations whose names match no rule
(private names, auxiliary lemmas) are copied under `_transported.<first dst>`.
-/

namespace SorobanLeanAeneas.Transport

open Lean Elab Command Meta

/-- Prefix renaming: the first rule whose source is a prefix of `n`. -/
def renameByRules (rules : List (Name × Name)) (n : Name) : Option Name :=
  rules.findSome? fun (src, dst) => if src.isPrefixOf n then some (n.replacePrefix src dst) else none

/-- Copy of a definition or theorem under `target`, with `f` applied to its type and body. -/
def copyDecl (f : Expr → Expr) (target : Name) : ConstantInfo → Option Declaration
  | .defnInfo d =>
    some (.defnDecl (mkDefinitionValEx target d.levelParams (f d.type) (f d.value) d.hints d.safety [target]))
  | .thmInfo t =>
    some (.thmDecl { toConstantVal := ⟨target, t.levelParams, f t.type⟩, value := f t.value, all := [target] })
  | _ => none

/-- Constants used by a declaration, including constructor types for an inductive structure. -/
def usedConstants (env : Environment) (info : ConstantInfo) : Array Name :=
  let base := info.type.getUsedConstants ++
    ((info.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
  match info with
  | .inductInfo i =>
      i.ctors.foldl (init := base) fun acc ctor =>
        match env.find? ctor with
        | some (.ctorInfo c) => acc ++ c.type.getUsedConstants
        | _ => acc
  | _ => base

/-- Rebuild a (non-mutual) structure's kernel inductive declaration under renamed constants. -/
def copyStructureDecl (env : Environment) (f : Expr → Expr) (rename : Name → Name)
    (target : Name) (i : InductiveVal) : CommandElabM Declaration := do
  unless i.all = [i.name] do
    throwError "transport_theorems: cannot transport mutual structure {i.name}"
  let mut ctors : List Constructor := []
  for ctorName in i.ctors do
    let some (.ctorInfo ctor) := env.find? ctorName
      | throwError "transport_theorems: missing constructor {ctorName} for structure {i.name}"
    let ctor' : Lean.Constructor := ⟨rename ctorName, f ctor.type⟩
    ctors := ctors.concat ctor'
  return .inductDecl i.levelParams i.numParams
    [⟨target, f i.type, ctors⟩] i.isUnsafe

/-- Theorems currently registered with Aeneas' `@[step]`. -/
def stepTheorems (env : Environment) : NameSet :=
  let s := Aeneas.Step.stepAttr.ext.getState env
  s.rules.foldl (init := {}) fun acc _ dt =>
    dt.values.foldl (init := acc) fun acc thm =>
      if s.deactivated.contains thm then acc else acc.insert thm

syntax (name := transportTheorems)
  "transport_theorems " ident " with " sepBy1(ident " => " ident, ", ") : command

/-- Copies the declarations; on any error the caller restores the environment. -/
def transportCore (modId : Ident) (srcs dsts : Array Ident) : CommandElabM Unit := do
  let env ← getEnv
  let modName := modId.getId
  let rules := (srcs.zip dsts).toList.map fun (s, d) => (s.getId, d.getId)
  let some (_, firstDst) := rules.head? | throwError "transport_theorems: no rules"
  let some modIdx := env.getModuleIdx? modName
    | throwError "transport_theorems: {modName} is not imported"
  let simpSet ← liftTermElabM getSimpTheorems
  let steps := stepTheorems env
  -- The module's own declarations, except those regenerated for the targets instead of copied:
  -- reserved names (equation lemmas) and the `mvcgen_spec` companions `@[step]` creates.
  let srcNames := env.header.moduleData[modIdx.toNat]!.constNames.filter fun n =>
    !isReservedName env n && !(n matches .str _ "mvcgen_spec" && steps.contains n.getPrefix)
  let srcSet : NameSet := srcNames.foldl (·.insert ·) {}
  let targetOf (n : Name) : Name :=
    (renameByRules rules n).getD ((`_transported ++ firstDst) ++ n)
  let renameConst (n : Name) : Name :=
    if srcSet.contains n then targetOf n else (renameByRules rules n).getD n
  -- A reference to a source declaration's equation lemma waits for that declaration.
  let deps (info : ConstantInfo) : List Name :=
    ((usedConstants env info).filterMap
      fun c => if srcSet.contains c then some c
        else if srcSet.contains c.getPrefix then some c.getPrefix else none).toList
  let mut pending := srcNames.toList
  let mut done : NameSet := {}
  let mut structures : Array (Name × Name) := #[]
  let mut copied := 0
  while !pending.isEmpty do
    let mut rest := []
    for srcName in pending do
      if done.contains srcName then
        continue
      let some info := env.find? srcName | continue
      if (deps info).any fun d => d != srcName && !done.contains d then
        rest := srcName :: rest
        continue
      let target := targetOf srcName
      if (← getEnv).contains target then
        -- An attribute applied to an earlier copy can regenerate an internal auxiliary (the
        -- `_simp_n` lemma of `@[simp]`); reuse it. Anything else is a genuine clash.
        unless srcName.isInternalDetail do
          throwError "transport_theorems: {target} already exists"
        done := done.insert srcName
        continue
      -- Resolve every referenced constant on the target side. Equation lemmas are realised on
      -- demand. Lean shares identical auxiliary proofs between declarations, so an internal
      -- auxiliary with no target-side twin keeps its source name; the kernel checks the result
      -- either way. Any other missing target constant is an error.
      let used := usedConstants env info
      let mut resolved : NameMap Name := {}
      for c in used do
        let c' := renameConst c
        if c' == c || srcSet.contains c then
          resolved := resolved.insert c c'
          continue
        unless (← getEnv).contains c' do
          try liftCoreM <| executeReservedNameAction c' catch _ => pure ()
        if (← getEnv).contains c' then
          resolved := resolved.insert c c'
        else if c.isInternalDetail then
          resolved := resolved.insert c c
        else
          throwError "transport_theorems: {srcName} needs {c'}, which does not exist on the target side"
      let resolvedMap := resolved
      let renameExpr (e : Expr) : Expr :=
        let e := e.replace fun
          | .const n ls => some (.const ((resolvedMap.find? n).getD n) ls)
          | _ => none
        e.replace fun
          | .proj n i self => some (.proj (renameConst n) i self)
          | _ => none
      let decl ← match info with
        | .inductInfo i =>
            unless isStructure env srcName do
              throwError "transport_theorems: cannot transport {srcName} (only definitions, theorems and structures are supported)"
            copyStructureDecl env renameExpr targetOf target i
        | _ =>
            let some decl := copyDecl renameExpr target info
              | throwError "transport_theorems: cannot transport {srcName} (only definitions, theorems and structures are supported)"
            pure decl
      try
        liftCoreM <| withOptions (fun o => o.setBool `Elab.async false) <| addDecl decl
      catch e =>
        throwError "transport_theorems: {target} does not check against the target definitions:\n{e.toMessageData}"
      if info matches .inductInfo _ then
        let some structInfo := getStructureInfo? env srcName
          | throwError "transport_theorems: missing structure metadata for {srcName}"
        let fields := structInfo.fieldNames.map fun fieldName =>
          let field := (structInfo.fieldInfo.find? (fun field => field.fieldName = fieldName)).get!
          {
            fieldName := field.fieldName
            projFn := renameConst field.projFn
            subobject? := field.subobject?.map renameConst
            binderInfo := field.binderInfo
            autoParam? := field.autoParam?.map renameExpr
          }
        modifyEnv fun current => Lean.registerStructure current { structName := target, fields }
        for field in structInfo.fieldInfo do
          if let some projection := env.getProjectionFnInfo? field.projFn then
            modifyEnv fun current => Lean.addProjectionFnInfo current (renameConst field.projFn)
              (renameConst projection.ctorName) projection.numParams projection.i projection.fromClass
        structures := structures.push (srcName, target)
      liftCoreM <| enableRealizationsForConst target
      if info matches .inductInfo _ then
        liftCoreM <| withOptions (fun o => o.setBool `Elab.async false) <| compileDecls #[target]
      else if info matches .defnInfo _ then
        liftCoreM <| withOptions (fun o => o.setBool `Elab.async false) <|
          compileDecl decl (logErrors := false)
        setReducibilityStatus target (getReducibilityStatusCore env srcName)
      if simpSet.isLemma (.decl srcName) then
        elabCommand (← `(attribute [simp] $(mkIdent target):ident))
      if steps.contains srcName then
        elabCommand (← `(attribute [step] $(mkIdent target):ident))
      if let .inductInfo i := info then
        -- `addDecl` creates these constants as part of the inductive declaration. Do not try
        -- to copy their `ctorInfo`/`recInfo` entries separately on the next dependency pass.
        for generated in i.ctors ++ [srcName.appendCore `rec] do
          if srcSet.contains generated then
            done := done.insert generated
            copied := copied + 1
      done := done.insert srcName
      copied := copied + 1
    if rest.length == pending.length then
      throwError "transport_theorems: cyclic declarations {rest}"
    pending := rest.reverse

  -- `addDecl` supplies the kernel constants, but record syntax and projection reduction also use
  -- elaborator metadata. Restore it only after every projection has itself passed kernel checking.
  for (source, target) in structures do
    let some structInfo := getStructureInfo? env source
      | throwError "transport_theorems: missing structure metadata for {source}"
    let renameName (n : Name) :=
      if srcSet.contains n then targetOf n else (renameByRules rules n).getD n
    let parents := structInfo.parentInfo.map fun parent => {
      structName := renameName parent.structName
      subobject := parent.subobject
      projFn := renameName parent.projFn
    }
    setStructureParents target parents
    discard <| computeStructureResolutionOrder target false
  logInfo m!"transport_theorems: {copied} declarations transported from {modName}"

@[command_elab transportTheorems]
def elabTransportTheorems : CommandElab := fun stx => do
  let `(transport_theorems $modId:ident with $[$srcs:ident => $dsts:ident],*) := stx
    | throwUnsupportedSyntax
  -- All or nothing: a failed transport leaves no partial copies behind.
  let saved ← getEnv
  try
    transportCore modId srcs dsts
  catch e =>
    setEnv saved
    throw e

end SorobanLeanAeneas.Transport
