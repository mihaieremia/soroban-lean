import Audit
import EndToEnd
open Lean Elab Command

/- This theorem is a conditional composition. Never admit it as a
    production certificate on the strength of its dependency graph. -/
/-- error: expected a closed SorobanUniversal.Agreement -/
#guard_msgs in
#require_closed_agreement SorobanUniversal.Sequence.Evaluation.compose via SorobanUniversal.Sequence.Dataflow.compose

run_cmd do
  let env ← getEnv
  let root := `SorobanUniversal.Sequence.Evaluation.compose
  let (_, seen) := (ProductionReplay.visit env root).run {}
  SorobanAudit.checkDecls m!"{root}" #[root]
  for n in seen.toList do
    IO.println s!"SRBL_DEPENDENCY {n}"
