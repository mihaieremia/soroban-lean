import NativeLinkerX2.Code.Funs
import SorobanLean.Host.GuestContext
import SorobanLean.ProofAudit

namespace NativeLinkerX2

open Aeneas Aeneas.Std
open NativeLinkerX2.Code
open SorobanLean.Host SorobanLean.Wasm
open Code.vm.func_info

private theorem module_byte : native_x2_link_projection.MODULE = .ok 120#u8 := by
  unfold native_x2_link_projection.MODULE
  cbv

private theorem field_byte : native_x2_link_projection.FIELD = .ok 50#u8 := by
  unfold native_x2_link_projection.FIELD
  cbv

/-- On the compact symbol projection, 0 means a different symbol, 1 means an
incompatible Wasm type, and 2 selects the protocol-version wrapper. -/
theorem link_projection (moduleName fieldName : U8) (params results : U32)
    (isI64 : Bool) :
    native_x2_link_projection moduleName fieldName params results isI64 =
      .ok (if (moduleName != 120#u8) || (fieldName != 50#u8) then 0#u8
        else if (params != 0#u32) || (results != 1#u32) || !isI64 then 1#u8 else 2#u8) := by
  simp only [native_x2_link_projection, module_byte, field_byte, bind_ok,
    Code.I64.Insts.Soroban_wasmiFuncInto_funcWasmType.ty,
    Code.TupleT1.Insts.Soroban_wasmiFuncInto_funcWasmTypeListArrayValueType1IntoIterValueType1ArrayUntypedValue1IntoIterUntypedValue1ValueTypeValueTypeUntypedValueUntypedValue.LEN]
  have castWord : UScalar.cast .U32 1#usize = 1#u32 := by
    apply UScalar.eq_of_val_eq
    simp [UScalar.cast_val_eq]
  have lengthCast : lift (UScalar.cast .U32 1#usize) = .ok 1#u32 := by rw [castWord]; rfl
  rw [lengthCast]
  by_cases hModule : moduleName = 120#u8 <;>
    by_cases hField : fieldName = 50#u8 <;>
    by_cases hParams : params = 0#u32 <;>
    by_cases hResults : results = 1#u32 <;>
    cases isI64 <;>
    simp [hModule, hField, hParams, hResults, bind_ok]
  simpa using hResults

/-- For any in-bounds decoded Wasm signature, the x/2 linker projection agrees
with the context import check. A nonzero count suffices for the parameter
projection, since the selected wrapper is nullary. -/
theorem protocol_version_import_matches (wasm : Module) (index : Nat) (signature : FuncType)
    (found : wasm.types[index]? = some signature) :
    GuestContext.operation ⟨"x", "2", index⟩ = some .ledgerVersion ∧
    native_x2_link_projection 120#u8 50#u8 (if signature.params.isEmpty then 0#u32 else 1#u32)
        (if signature.result.isSome then 1#u32 else 0#u32) (signature.result == some .i64) =
      .ok (if (GuestContext.linkImport wasm ⟨"x", "2", index⟩).isOk then 2#u8 else 1#u8) := by
  refine ⟨rfl, ?_⟩
  rw [link_projection]
  cases empty : signature.params.isEmpty <;>
    cases result : signature.result with
    | none =>
      simp [GuestContext.linkImport, GuestContext.supports, GuestContext.operation, found,
        empty, result, Except.isOk, Except.toBool]
    | some kind =>
      cases kind <;>
        simp [GuestContext.linkImport, GuestContext.supports, GuestContext.operation, found,
          empty, result, Except.isOk, Except.toBool]
      all_goals rfl

end NativeLinkerX2

#audit_soroban_theorem NativeLinkerX2.link_projection
#audit_soroban_theorem NativeLinkerX2.protocol_version_import_matches
