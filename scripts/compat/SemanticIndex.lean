import SorobanLean

open Lean Elab Command

namespace SemanticIndex

private def included (n : Name) : Bool :=
  (`SorobanLean.Host).isPrefixOf n || (`SorobanLean.SDK).isPrefixOf n

private def names (e : Expr) : Array String :=
  (e.getUsedConstants.filter included).map Name.toString

-- Record elaborated theorem statements separately from dependencies in proof
-- terms. Neither occurrence establishes SDK or production correspondence.
run_cmd do
  let env ← getEnv
  for (n, ci) in env.constants.map₁.toList do
    unless included n && !n.isInternal do continue
    let some idx := env.getModuleIdxFor? n | continue
    let kind := match ci with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .inductInfo _ => "inductive"
      | .opaqueInfo _ => "opaque"
      | .axiomInfo _ => "axiom"
      | _ => "generated"
    let refs := match ci with
      | .thmInfo info => names info.value
      | .defnInfo info => names info.value
      | _ => #[]
    let payload := Json.mkObj [
      ("name", toJson n.toString), ("kind", toJson kind),
      ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
      ("statement_references", toJson (names ci.type)), ("body_references", toJson refs)]
    IO.println ("SRBL_DECL " ++ payload.compress)

end SemanticIndex
