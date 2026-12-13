import SorobanLean.ProofAudit

open Lean Elab Command

namespace ProductionReplay

/-- Only traverse actual theorem proof terms. A reference in an unrelated
declaration or just in the target statement cannot discharge a duty. -/
partial def visit (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n then return
  let some (.thmInfo info) := env.find? n | return
  modify (·.insert n)
  info.value.getUsedConstants.forM (visit env)

/-- All free phase, registration and state hypotheses must already have been
discharged. A quantified composition lemma is not a closed certificate.
The source and elaborated type pins separately identify the intended concrete
production callback, model, observation fields and signature. -/
elab "#require_closed_agreement " root:ident " via " required:ident,+ : command => do
  let env ← getEnv
  let some (.thmInfo info) := env.find? root.getId
    | throwErrorAt root "expected production theorem"
  unless info.levelParams.isEmpty && info.type.getAppFn.isConstOf `SorobanUniversal.Agreement do
    throwErrorAt root "expected a closed SorobanUniversal.Agreement"
  let (_, seen) := (visit env root.getId).run {}
  for duty in required.getElems do
    unless seen.contains duty.getId && duty.getId != root.getId do
      throwErrorAt duty "missing linked theorem {duty.getId}"
  SorobanAudit.checkDecls m!"{root.getId}" #[root.getId]

end ProductionReplay
