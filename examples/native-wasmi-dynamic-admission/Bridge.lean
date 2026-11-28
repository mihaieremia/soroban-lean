import NativeWasmiDynamicAdmission.Code.Funs
import NativeWasmiDynamicAdmission.ArtifactBytes
import SorobanLean.ProofAudit
import SorobanLean.Wasm.Artifact
import SorobanLean.Wasm.VM

namespace NativeWasmiDynamicAdmission

open Aeneas.Std
open SorobanLean Wasm

inductive Tag where
  | i32 | i64 | f32 | f64 | funcRef | externRef
  deriving DecidableEq

/-- Reference identities are opaque. A `none` reference represents Wasmi's native null. -/
inductive Slot where
  | i32 (bits : BitVec 32)
  | i64 (bits : BitVec 64)
  | f32 (bits : BitVec 32)
  | f64 (bits : BitVec 64)
  | funcRef (index : Option Nat)
  | externRef (index : Option Nat)

def tag : Slot → Tag
  | .i32 _ => .i32
  | .i64 _ => .i64
  | .f32 _ => .f32
  | .f64 _ => .f64
  | .funcRef _ => .funcRef
  | .externRef _ => .externRef

def defaultSlot : Tag → Slot
  | .i32 => .i32 0
  | .i64 => .i64 0
  | .f32 => .f32 0
  | .f64 => .f64 0
  | .funcRef => .funcRef none
  | .externRef => .externRef none

abbrev Check := core.result.Result Unit U8

/-- Error markers represent Wasmi's three dynamic mismatch variants in order of precedence. -/
def checks (paramLength paramTypes resultLength : Bool) : Check :=
  if !paramLength then .Err 1#u8
  else if !paramTypes then .Err 2#u8
  else if !resultLength then .Err 3#u8
  else .Ok ()

theorem native_checks (paramLength paramTypes resultLength : Bool) :
    Code.admit paramLength paramTypes resultLength = .ok (checks paramLength paramTypes resultLength) := by
  cases paramLength <;> cases paramTypes <;> cases resultLength <;> rfl

/-- The audited zip writes one value for each pair of a prior slot and a signature result type. -/
def initializeOutputs (outputs : List Slot) (resultTypes : List Tag) : List Slot :=
  List.zipWith (fun _ resultTag => defaultSlot resultTag) outputs resultTypes

theorem output_defaults (outputs : List Slot) (resultTypes : List Tag)
    (aligned : resultTypes.length = outputs.length) :
    initializeOutputs outputs resultTypes = resultTypes.map defaultSlot := by
  induction resultTypes generalizing outputs with
  | nil => cases outputs <;> simp_all [initializeOutputs]
  | cons resultTag rest ih =>
    cases outputs with
    | nil => simp at aligned
    | cons old tail =>
      have sizes := Nat.succ.inj aligned
      change defaultSlot resultTag :: initializeOutputs tail rest = defaultSlot resultTag :: rest.map defaultSlot
      rw [ih tail sizes]

theorem output_tags (resultTypes : List Tag) : (resultTypes.map defaultSlot).map tag = resultTypes := by
  induction resultTypes with
  | nil => rfl
  | cons type rest ih => cases type <;> simp [defaultSlot, tag, ih]

def verify (params results : List Tag) (inputs outputs : List Slot) : Result (Check × List Slot) := do
  let status ← Code.admit (decide (params.length = inputs.length)) (decide (params = inputs.map tag))
    (decide (results.length = outputs.length))
  match status with
  | .Err error => .ok (.Err error, outputs)
  | .Ok () => .ok (.Ok (), initializeOutputs outputs results)

theorem admission_preserves_or_replaces_buffer (params results : List Tag) (inputs outputs : List Slot) :
    verify params results inputs outputs =
      .ok (if params.length ≠ inputs.length then (.Err 1#u8, outputs)
        else if params ≠ inputs.map tag then (.Err 2#u8, outputs)
        else if results.length ≠ outputs.length then (.Err 3#u8, outputs)
        else (.Ok (), results.map defaultSlot)) := by
  rw [verify, native_checks, bind_ok]
  by_cases inputLength : params.length = inputs.length
  · by_cases inputTags : params = inputs.map tag
    · by_cases resultLength : results.length = outputs.length
      · simp [checks, inputTags, resultLength, output_defaults _ _ resultLength]
      · simp [checks, inputTags, resultLength]
    · simp [checks, inputLength, inputTags]
  · simp [checks, inputLength]

private def fromWasmType : ValType → Tag
  | .i32 => .i32
  | .i64 => .i64

def FixtureProperty (core : Wasm.Module) : Prop :=
  core.exports.find? (fun item => item.name == "run") = some ⟨"run", .func, 1⟩ ∧
  ∃ ty : FuncType, VM.functionType core 1 = .ok ty ∧ ty = ⟨#[], some .i64⟩ ∧
    ∀ prior, verify (ty.params.toList.map fromWasmType) (ty.result.toList.map fromWasmType) [] [prior] =
      .ok (.Ok (), [.i64 0])

private def fixture : Wasm.Module := {
  types := #[⟨#[], some .i64⟩]
  imports := #[⟨"x", "2", 0⟩]
  functions := #[⟨0, #[], [.call 0]⟩]
  exports := #[⟨"run", .func, 1⟩]
  custom := #[("contractenvmetav0", ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0])]
}

set_option maxRecDepth 8192 in
theorem exact_fixture_initializes_i64 : Artifact.Satisfies ArtifactBytes.bytes 30 FixtureProperty := by
  refine ⟨⟨fixture, ⟨30, 0⟩, by cbv, by cbv, by cbv⟩, by cbv, ⟨#[], some .i64⟩, rfl, rfl, ?_⟩
  intro prior
  rw [admission_preserves_or_replaces_buffer]
  rfl

end NativeWasmiDynamicAdmission

#audit_soroban_theorem NativeWasmiDynamicAdmission.native_checks
#audit_soroban_theorem NativeWasmiDynamicAdmission.output_defaults
#audit_soroban_theorem NativeWasmiDynamicAdmission.output_tags
#audit_soroban_theorem NativeWasmiDynamicAdmission.admission_preserves_or_replaces_buffer
#audit_soroban_artifact_theorem NativeWasmiDynamicAdmission.exact_fixture_initializes_i64 for NativeWasmiDynamicAdmission.ArtifactBytes.bytes
