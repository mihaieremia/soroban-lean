import NativeX2Preflight.Code.Funs
import NativeX2Preflight.ArtifactBytes
import SorobanLean.Host.GuestError
import SorobanLean.Host.SymbolCodec
import SorobanLean.ProofAudit
import SorobanLean.Wasm.Artifact
import SorobanLean.Wasm.VM

namespace NativeX2Preflight

open Aeneas.Std
open SorobanLean Host Wasm

abbrev Gate := core.result.Result Unit U64
abbrev Decision := core.result.Result U8 U64

def missingExport : U64 := ⟨GuestError.word ⟨1, 3⟩⟩
def exportIsNotAFunction : U64 := ⟨GuestError.word ⟨1, 8⟩⟩
def argumentLimitExceeded : U64 := ⟨GuestError.word ⟨1, 2⟩⟩

private theorem missing_word : missingExport = 0x0000000300000103#u64 := by decide
private theorem wrong_kind_word : exportIsNotAFunction = 0x0000000800000103#u64 := by decide
private theorem cap_word : argumentLimitExceeded = 0x0000000200000103#u64 := by decide

/-- `none` is a missing export. The Boolean distinguishes a function from the other extern kinds.
    Success `0` returns `Void` immediately. Success `1` reaches mutable store borrow. -/
def model (symbol storeBorrow : Gate) (exported : Option Bool) (inputCount : Usize)
    (missingAsNoop : Bool) : Decision :=
  match symbol with
  | .Err error => .Err error
  | .Ok () =>
    match storeBorrow with
    | .Err error => .Err error
    | .Ok () =>
      match exported with
      | none => if missingAsNoop then .Ok 0#u8 else .Err missingExport
      | some false => .Err exportIsNotAFunction
      | some true => if inputCount > 32#usize then .Err argumentLimitExceeded else .Ok 1#u8

attribute [local simp] Code.preflight model missing_word wrong_kind_word cap_word
  core.result.Result.Insts.CoreOpsTry.branch
  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual core.convert.FromSame

theorem extracted_preflight_matches (symbol storeBorrow : Gate) (exported : Option Bool)
    (inputCount : Usize) (missingAsNoop : Bool) :
    Code.preflight symbol storeBorrow exported inputCount missingAsNoop =
      .ok (model symbol storeBorrow exported inputCount missingAsNoop) := by
  cases symbol with
  | Err error => simp
  | Ok symbol =>
    cases symbol
    cases storeBorrow with
    | Err error => simp
    | Ok store =>
      cases store
      cases exported with
      | none => cases missingAsNoop <;> simp
      | some isFunction =>
        cases isFunction
        · simp
        · by_cases tooMany : inputCount > 32#usize <;> simp [tooMany]

def exportKind (core : Wasm.Module) (exportName : String) : Option Bool :=
  (core.exports.find? fun item => item.name == exportName).map fun item => item.kind == .func

def runSymbol : Value.Word := 0x037eb30e

def FixtureProperty (core : Wasm.Module) : Prop :=
  SymbolCodec.encodeSmall "run".toUTF8 = .ok runSymbol ∧
  SymbolCodec.decodeSmall runSymbol = .ok "run".toUTF8 ∧
  core.exports.find? (fun item => item.name == "run") = some ⟨"run", .func, 1⟩ ∧
  VM.functionType core 1 = .ok ⟨#[], some .i64⟩ ∧
  ∀ missingAsNoop, Code.preflight (.Ok ()) (.Ok ()) (exportKind core "run") 0#usize missingAsNoop =
    .ok (.Ok 1#u8)

private def fixture : Wasm.Module := {
  types := #[⟨#[], some .i64⟩]
  imports := #[⟨"x", "2", 0⟩]
  functions := #[⟨0, #[], [.call 0]⟩]
  exports := #[⟨"run", .func, 1⟩]
  custom := #[("contractenvmetav0", ByteArray.mk #[0, 0, 0, 0, 0, 0, 0, 30, 0, 0, 0, 0])]
}

set_option maxRecDepth 8192 in
theorem fixture_preflight : Artifact.Satisfies ArtifactBytes.bytes 30 FixtureProperty := by
  refine ⟨⟨fixture, ⟨30, 0⟩, by cbv, by cbv, by cbv⟩, by cbv, by cbv, by cbv, by cbv, ?_⟩
  intro missingAsNoop
  rw [extracted_preflight_matches]
  rfl

end NativeX2Preflight

#audit_soroban_theorem NativeX2Preflight.extracted_preflight_matches
#audit_soroban_artifact_theorem NativeX2Preflight.fixture_preflight for NativeX2Preflight.ArtifactBytes.bytes
