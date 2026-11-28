import SmallCredit.Artifact
import SorobanLean.Wasm.Artifact
import SorobanLean.Host.GuestU64

namespace SmallCredit

open SorobanLean.Wasm
open SorobanLean.Host

private def returnsCredit (core : Module) : Bool :=
  match GuestU64.runExport core "credit" #[19#64, 23#64] 30 with
  | .ok result => result == 42
  | .error _ => false

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem checked : Artifact.check SmallCredit.Artifact.bytes 30 returnsCredit = true := by
  cbv

/-- The validated artifact credits 23 to 19 within 30 VM steps. -/
theorem credit : Artifact.Satisfies SmallCredit.Artifact.bytes 30
    (fun core => GuestU64.runExport core "credit" #[19#64, 23#64] 30 = .ok 42) := by
  apply Artifact.satisfies_of_check (checked := checked)
  intro core good
  cases ran : GuestU64.runExport core "credit" #[19#64, 23#64] 30 with
  | error error => simp [returnsCredit, ran] at good
  | ok result => simpa [returnsCredit, ran] using good

end SmallCredit
