import SdkTypedVector.Artifact
import SdkTypedVector.Code.Funs
import SdkTypedVector.WasmProof
import SorobanLean.Wasm.Artifact

namespace SdkTypedVector.WasmBridge

open Aeneas.Std
open SorobanLean.Host (RuntimeVal)
open SorobanLean.Wasm
open SdkTypedVector.WasmProof

def sourceOutcome : Except Unit (Option (BitVec 32)) → core.result.Result (Option U32) Unit
  | .ok value => .Ok (value.map (fun bits => ⟨bits⟩))
  | .error () => .Err ()

private theorem status_matches (result : Except Unit (Option (BitVec 32))) :
    SdkTypedVector.Code.pop_status (sourceOutcome result) =
      .ok (⟨(status result).1⟩, ⟨(status result).2⟩) := by
  cases result with
  | error error => cases error; rfl
  | ok value => cases value <;> rfl

/-- The extracted classifier agrees with both Wasm status fields. The rest of
    the returned vector follows the typed SDK pop model on the audited inputs. -/
theorem wasm_returns_source_status : Artifact.Satisfies SdkTypedVector.Artifact.bytes 30
    (fun wasm => ∀ input ∈ inputs,
      match SorobanLean.SDK.Vector.try_pop_front decodeU32 input with
      | .ok (result, remaining) =>
        ∃ encoded : U32 × U32,
          SdkTypedVector.Code.pop_status (sourceOutcome result) = .ok encoded ∧
          popFront wasm input = .ok (response (encoded.1.bv, encoded.2.bv) remaining)
      | .error _ => False) := by
  obtain ⟨loaded, agreesAll⟩ := wasm_agrees
  refine ⟨loaded, fun input membership => ?_⟩
  have runtime := agreesAll input membership
  unfold agrees at runtime
  cases popped : SorobanLean.SDK.Vector.try_pop_front decodeU32 input with
  | error error => rw [popped] at runtime; exact runtime.elim
  | ok pair =>
    obtain ⟨result, remaining⟩ := pair
    rw [popped] at runtime
    exact ⟨(⟨(status result).1⟩, ⟨(status result).2⟩), status_matches result, runtime⟩

end SdkTypedVector.WasmBridge
