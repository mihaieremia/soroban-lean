module
public import Aeneas
public import NativeValAbi.Code.Types
@[expose] public section

open Aeneas.Std NativeValAbi.Code

namespace NativeValAbi.TagCast

def small : Array val.Tag :=
  #[.False, .True, .Void, .Error, .U32Val, .I32Val, .U64Small, .I64Small,
    .TimepointSmall, .DurationSmall, .U128Small, .I128Small, .U256Small, .I256Small,
    .SymbolSmall]

def objects : Array val.Tag :=
  #[.U64Object, .I64Object, .TimepointObject, .DurationObject, .U128Object, .I128Object,
    .U256Object, .I256Object, .BytesObject, .StringObject, .SymbolObject, .VecObject,
    .MapObject, .AddressObject, .MuxedAddressObject, .ExecutableTagObject]

def fromByte (value : U8) : Result val.Tag :=
  let tag := if 64 ≤ value.val then objects[value.val - 64]? else small[value.val]?
  match tag with
  | some valid => .ok valid
  | none => .fail .panic

end NativeValAbi.TagCast

/-- Charon uses this intrinsic only for the guarded u8-to-Tag cast. -/
@[rust_fun "core::intrinsics::transmute"]
noncomputable def core.intrinsics.transmute {Src : Type} (Dst : Type) (value : Src) :
    Result Dst := by
  classical
  exact if source : Src = U8 then
    if target : Dst = val.Tag then
      cast (congrArg Result target.symm) (NativeValAbi.TagCast.fromByte (cast source value))
    else .fail .panic
  else .fail .panic

/-- Model the macro-generated conversion through Object::is_val_type. -/
def object.Object.Insts.CoreConvertTryFromValConversionError.try_from
    (value : val.Val) : Result (core.result.Result object.Object val.ConversionError) :=
  let tag := (value.bv.extractLsb' 0 8).toNat
  .ok (if 63 < tag ∧ tag < 80 then .Ok value else .Err ⟨⟩)
