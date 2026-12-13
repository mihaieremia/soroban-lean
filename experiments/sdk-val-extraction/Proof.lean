import Val.Funs
import SorobanLean.SDK.PrimitiveCodecs

/-!
Production SDK 30 IntoVal and TryFromVal. The packing lemmas specialize
the existing experiments/abi-extraction argument to these generated bodies.
All environment operations are universally quantified. No host call is
assumed to succeed, and no implementation of Env is required here.
-/
namespace SDKVal
open Aeneas Aeneas.Std val_proofs
open val_proofs.soroban_env_common.val
open SorobanLean.Host.Value

set_option maxRecDepth 4096
variable {E Err : Type} (api : soroban_env_common.env.Env E Err) (env : E)

theorem packed_u (x : U32) : soroban_env_common.num.Val.from_u32 x = .ok ⟨fromU32 x.bv⟩ := by
  simp only [UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, UScalarTy.U32_numBits_eq,
    bind_ok, Nat.reduceLT, ite_true, Result.ok.injEq, UScalar.cast_bv_eq, UScalar.bv_or,
    soroban_env_common.num.Val.from_u32, Val.from_major_minor_and_tag,
    Val.from_body_and_tag, lift,
    HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, MINOR_BITS,
    TAG_BITS, UScalar.eq_equiv_bv_eq]
  change (((x.bv.setWidth 64 <<< 24) ||| 0#64) <<< 8) ||| 4#64 = _
  rw [fromU32, packFields_shift_or]
  simp [SorobanLean.Host.Value.Tag.u32Val]

theorem get_major (x : U64) : Val.get_major x = .ok ⟨major x.bv⟩ := by
  simp only [UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, UScalarTy.U32_numBits_eq,
    bind_ok, Nat.reduceLT, ite_true, Result.ok.injEq, UScalar.cast_bv_eq,
    Val.get_major, Val.get_body, HShiftRight.hShiftRight, UScalar.shiftRight_UScalar,
    UScalar.shiftRight, MINOR_BITS, TAG_BITS, UScalar.eq_equiv_bv_eq]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [major, body, hi, show 24+i < 56 by omega, ← Nat.add_assoc]

theorem mask : TAG_MASK = .ok 255#u64 := by
  simp only [TAG_MASK, TAG_BITS, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar,
    UScalar.shiftLeft, UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, Nat.reduceLT,
    ite_true, bind_ok]
  rfl

theorem get_tag (x : U64) : Val.get_tag_u8 x = .ok ⟨rawTag x.bv⟩ := by
  rw [Val.get_tag_u8, mask]
  simp only [bind_ok, lift, Result.ok.injEq, UScalar.eq_equiv_bv_eq, UScalar.cast_bv_eq,
    UScalar.bv_and, UScalarTy.U8_numBits_eq]
  change ((x.bv : BitVec 64) &&& 255#64).setWidth 8 = _
  simp [rawTag, BitVec.extractLsb', BitVec.setWidth_and]
  exact BitVec.and_allOnes

theorem packed_i (x : I32) : soroban_env_common.num.Val.from_i32 x = .ok ⟨fromI32 x.bv⟩ := by
  simp only [UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, UScalarTy.U32_numBits_eq,
    bind_ok, Nat.reduceLT, ite_true, Result.ok.injEq, UScalar.cast_bv_eq, UScalar.bv_or,
    soroban_env_common.num.Val.from_i32, Val.from_major_minor_and_tag,
    Val.from_body_and_tag, lift,
    HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, MINOR_BITS,
    TAG_BITS, UScalar.eq_equiv_bv_eq, IScalar.hcast_bv_eq]
  have h : x.bv.signExtend 32 = x.bv := BitVec.signExtend_eq _
  rw [h]
  change (((x.bv.setWidth 64 <<< 24) ||| 0#64) <<< 8) ||| 5#64 = _
  rw [fromI32, packFields_shift_or]
  simp [SorobanLean.Host.Value.Tag.i32Val]

theorem packed_bool (x : Bool) : Val.from_bool x = .ok ⟨fromBool x⟩ := by
  cases x <;> simp only [Val.from_bool, Val.from_body_and_tag, lift, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft,
    TAG_BITS, UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, Nat.reduceLT,
    ite_true, bind_ok, Bool.false_eq_true, ite_false] <;> rfl

theorem packed_void : Val.from_void = .ok ⟨fromVoid⟩ := by
  simp only [Val.from_void, Val.from_body_and_tag,
    lift, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar, UScalar.shiftLeft, TAG_BITS,
    UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, Nat.reduceLT, ite_true, bind_ok]
  rfl

theorem is_void_iff (x : U64) : Val.is_void x = .ok (decide (x.bv = fromVoid)) := by
  have v : Val.VOID = .ok ⟨fromVoid⟩ := by
    rw [Val.VOID, Val.from_void]
    simp only [Val.from_body_and_tag, lift, HShiftLeft.hShiftLeft,
      UScalar.shiftLeft_UScalar, UScalar.shiftLeft, TAG_BITS, UScalar.ofNatCore_val_eq,
      UScalarTy.U64_numBits_eq, Nat.reduceLT, ite_true, bind_ok]
    rfl
  simp only [Val.is_void, v, Val.shallow_eq, bind_ok, UScalar.eq_equiv_bv_eq]

theorem matches_tag (x : U64) (t : soroban_env_common.val.Tag) :
    Val.has_tag x t = .ok (decide (rawTag x.bv = (read_discriminant t).bv)) := by
  simp only [Val.has_tag, get_tag, bind_ok, lift, UScalar.eq_equiv_bv_eq, UScalar.cast_bv_eq,
    UScalarTy.U8_numBits_eq, BitVec.setWidth_eq]

def conversion {α β} (cast : α → β) (o : Option α) : core.result.Result β Unit :=
  match o with
  | none => .Err ()
  | some v => .Ok (cast v)

theorem unpacked_u (x : U64) :
    decode_u32 api env x = .ok (conversion (fun bits => (⟨bits⟩ : U32)) (tryU32 x.bv)) := by
  simp only [decode_u32,
    U32.Insts.Soroban_env_commonConvertTryFromValEValConversionErrorClause0_Clause0_Error.try_from_val,
    U32.Insts.CoreConvertTryFromValConversionError.try_from,
    U32.Insts.Soroban_env_commonValValConvertConversionError.try_convert,
    U32.Insts.Soroban_env_commonValValConvertConversionError.is_val_type,
    U32.Insts.Soroban_env_commonValValConvertConversionError.unchecked_from_val,
    get_major, matches_tag, bind_ok, decide_eq_true_eq, tryU32,
    show (read_discriminant Tag.U32Val).bv = SorobanLean.Host.Value.Tag.u32Val by rfl]
  split <;> simp only [bind_ok, conversion]

theorem unpacked_i (x : U64) :
    decode_i32 api env x = .ok (conversion (fun bits => (⟨bits⟩ : I32)) (tryI32 x.bv)) := by
  simp only [decode_i32,
    I32.Insts.Soroban_env_commonConvertTryFromValEValConversionErrorClause0_Clause0_Error.try_from_val,
    I32.Insts.CoreConvertTryFromValConversionError.try_from,
    I32.Insts.Soroban_env_commonValValConvertConversionError.try_convert,
    I32.Insts.Soroban_env_commonValValConvertConversionError.is_val_type,
    I32.Insts.Soroban_env_commonValValConvertConversionError.unchecked_from_val,
    get_major, matches_tag, bind_ok, decide_eq_true_eq, tryI32,
    show (read_discriminant Tag.I32Val).bv = SorobanLean.Host.Value.Tag.i32Val by rfl]
  split <;> simp only [bind_ok, conversion]; rfl

theorem unpacked_bool (x : U64) :
    decode_bool api env x = .ok (conversion id (tryBool x.bv)) := by
  simp only [decode_bool,
    Bool.Insts.Soroban_env_commonConvertTryFromValEValConversionErrorClause0_Clause0_Error.try_from_val,
    Bool.Insts.CoreConvertTryFromValConversionError.try_from,
    Bool.Insts.Soroban_env_commonValValConvertConversionError.try_convert,
    matches_tag, bind_ok, decide_eq_true_eq, tryBool,
    show (read_discriminant Tag.True).bv = SorobanLean.Host.Value.Tag.trueVal by rfl,
    show (read_discriminant Tag.False).bv = SorobanLean.Host.Value.Tag.falseVal by rfl]
  split
  · simp only [bind_ok, conversion]; rfl
  · split <;> simp only [bind_ok, conversion]; rfl


theorem unpacked_unit (x : U64) :
    decode_unit api env x = .ok (if rawTag x.bv = .void then .Ok () else .Err ()) := by
  simp only [decode_unit,
    Tuple.Insts.Soroban_env_commonConvertTryFromValEValConversionErrorClause0_Clause0_Error.try_from_val,
    Tuple.Insts.CoreConvertTryFromValConversionError.try_from,
    Tuple.Insts.Soroban_env_commonValValConvertConversionError.try_convert,
    Tuple.Insts.Soroban_env_commonValValConvertConversionError.is_val_type,
    Tuple.Insts.Soroban_env_commonValValConvertConversionError.unchecked_from_val,
    matches_tag, bind_ok, decide_eq_true_eq,
    show (read_discriminant Tag.Void).bv = SorobanLean.Host.Value.Tag.void by rfl]
  split <;> simp only [bind_ok]

theorem into_u32 (x : U32) :
    encode_u32 api env x = .ok ⟨fromU32 x.bv⟩ := by
  simp only [encode_u32, soroban_sdk.env.IntoVal.Blanket.into_val, soroban_sdk.env.FromVal.Blanket.from_val,
    Val.Insts.Soroban_env_commonConvertTryFromValEU32ConversionErrorClause0_Clause0_Error.try_from_val,
    core.convert.IntoFrom.into, Val.Insts.CoreConvertFromU32.from,
    packed_u, bind_ok, Val.Insts.CoreConvertFromU32Val.from]
  rfl

theorem into_i32 (x : I32) :
    encode_i32 api env x = .ok ⟨fromI32 x.bv⟩ := by
  simp only [encode_i32, soroban_sdk.env.IntoVal.Blanket.into_val, soroban_sdk.env.FromVal.Blanket.from_val,
    Val.Insts.Soroban_env_commonConvertTryFromValEI32ConversionErrorClause0_Clause0_Error.try_from_val,
    core.convert.IntoFrom.into, Val.Insts.CoreConvertFromI32.from,
    packed_i, bind_ok, Val.Insts.CoreConvertFromI32Val.from]
  rfl

theorem into_bool (x : Bool) :
    encode_bool api env x = .ok ⟨fromBool x⟩ := by
  simp only [encode_bool, soroban_sdk.env.IntoVal.Blanket.into_val, soroban_sdk.env.FromVal.Blanket.from_val,
    Val.Insts.Soroban_env_commonConvertTryFromValEBoolConversionErrorClause0_Clause0_Error.try_from_val,
    core.convert.IntoFrom.into, Val.Insts.CoreConvertFromBool.from,
    packed_bool, bind_ok, Val.Insts.CoreConvertFromSdkBool.from]
  rfl

theorem into_unit (x : Unit) :
    encode_unit api env x = .ok ⟨fromVoid⟩ := by
  simp only [encode_unit, soroban_sdk.env.IntoVal.Blanket.into_val, soroban_sdk.env.FromVal.Blanket.from_val,
    Val.Insts.Soroban_env_commonConvertTryFromValETupleConversionErrorClause0_Clause0_Error.try_from_val,
    core.convert.IntoFrom.into, Val.Insts.CoreConvertFromTuple.from,
    packed_void, bind_ok, Val.Insts.CoreConvertFromVoid.from]
  rfl

theorem into_option (x : Option U32) :
    encode_option api env x = .ok ⟨x.elim fromVoid (fun v => fromU32 v.bv)⟩ := by
  cases x with
  | none =>
    have v : Val.VOID = .ok ⟨fromVoid⟩ := by rw [Val.VOID, packed_void]
    simp only [encode_option, soroban_sdk.env.IntoVal.Blanket.into_val, soroban_sdk.env.FromVal.Blanket.from_val,
      Val.Insts.Soroban_env_commonConvertTryFromValEOptionClause1_ErrorClause0_Clause0_Error.try_from_val,
      v, bind_ok, core.convert.IntoFrom.into, Val.Insts.CoreConvertFromVoid.from]
    rfl
  | some x =>
    simp only [encode_option, soroban_sdk.env.IntoVal.Blanket.into_val, soroban_sdk.env.FromVal.Blanket.from_val,
      Val.Insts.Soroban_env_commonConvertTryFromValEOptionClause1_ErrorClause0_Clause0_Error.try_from_val,
      soroban_env_common.convert.TryIntoVal.Blanket.try_into_val,
      Val.Insts.Soroban_env_commonConvertTryFromValEU32ConversionErrorClause0_Clause0_Error.try_from_val,
      core.convert.IntoFrom.into, Val.Insts.CoreConvertFromU32.from,
      packed_u, bind_ok, Val.Insts.CoreConvertFromU32Val.from]
    rfl

def optionResult (w : Word) : core.result.Result (Option U32) Unit :=
  if w = fromVoid then .Ok none
  else conversion (fun bits => some (⟨bits⟩ : U32)) (tryU32 w)

theorem unpacked_option (w : U64) :
    decode_option api env w = .ok (optionResult w.bv) := by
  have item := unpacked_u api env w
  unfold decode_u32 at item
  simp only [decode_option,
    core.option.Option.Insts.Soroban_env_commonConvertTryFromValEValClause1_ErrorClause0_Clause0_Error.try_from_val,
    is_void_iff, bind_ok, decide_eq_true_eq, optionResult, item]
  split
  · rfl
  · cases tryU32 w.bv <;> simp only [conversion, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
    simp [Bind.bind]


theorem conversion_error :
    soroban_env_common.error.Error.Insts.CoreConvertFromConversionError.from () =
      .ok ⟨packFields 8 8 3⟩ := by
  simp only [soroban_env_common.error.Error.Insts.CoreConvertFromConversionError.from,
    soroban_env_common.error.Error.from_type_and_code,
    soroban_env_common.error.Error.from_major_minor, Val.from_major_minor_and_tag,
    Val.from_body_and_tag, lift, HShiftLeft.hShiftLeft, UScalar.shiftLeft_UScalar,
    UScalar.shiftLeft, MINOR_BITS, TAG_BITS, UScalar.ofNatCore_val_eq,
    UScalarTy.U64_numBits_eq, Nat.reduceLT, ite_true, bind_ok]
  rfl

open SorobanLean.Host SorobanLean.Host.GuestAbi SorobanLean.SDK.StorageCodecs

/-- The SDK and guest decoder agree on every value produced by IntoVal.
The Rust decoder laws above separately characterize all 64-bit inputs. -/
def Refines (enc : α → Result U64) (dec : U64 → Result (core.result.Result α Unit))
    (codec : ValCodec β) (toModel : α → β) : Prop :=
  ∀ x f, ∃ w, enc x = .ok w ∧ dec w = .ok (.Ok x) ∧
    encode f (codec.encode (toModel x)) = .ok (w.bv, f) ∧
    codec.fromGuest f w.bv = .ok (toModel x)

theorem sdk_u32 : Refines (encode_u32 api env) (decode_u32 api env)
    ValCodec.u32 (fun x => UInt32.ofBitVec x.bv) := by
  intro x f
  refine ⟨_, into_u32 api env x, ?_, rfl, ?_⟩
  · rw [unpacked_u, tryU32_fromU32]; rfl
  · exact (ValCodec.guest_roundtrip ValCodec.u32 (UInt32.ofBitVec x.bv) (f := f) rfl).1

theorem sdk_i32 : Refines (encode_i32 api env) (decode_i32 api env)
    ValCodec.i32 (fun x => Int32.ofBitVec x.bv) := by
  intro x f
  refine ⟨_, into_i32 api env x, ?_, rfl, ?_⟩
  · rw [unpacked_i, tryI32_fromI32]; rfl
  · exact (ValCodec.guest_roundtrip ValCodec.i32 (Int32.ofBitVec x.bv) (f := f) rfl).1

theorem sdk_bool : Refines (encode_bool api env) (decode_bool api env) ValCodec.bool id := by
  intro x f
  refine ⟨_, into_bool api env x, ?_, rfl, ?_⟩
  · rw [unpacked_bool, tryBool_fromBool]; rfl
  · exact (ValCodec.guest_roundtrip ValCodec.bool x (f := f) rfl).1

theorem sdk_unit : Refines (encode_unit api env) (decode_unit api env) ValCodec.unit id := by
  intro x f
  cases x
  refine ⟨_, into_unit api env (), ?_, rfl, ?_⟩
  · rw [unpacked_unit]; rfl
  · exact (ValCodec.guest_roundtrip ValCodec.unit () (f := f) rfl).1

def u32Option := ValCodec.u32.sdkOption (by intro x h; cases h)

theorem sdk_option : Refines (encode_option api env) (decode_option api env)
    u32Option (Option.map (fun x => UInt32.ofBitVec x.bv)) := by
  intro x f
  refine ⟨_, into_option api env x, ?_, ?_, ?_⟩
  · rw [unpacked_option]
    cases x with
    | none => simp [optionResult]
    | some a =>
      have ne : fromU32 a.bv ≠ fromVoid := by
        intro h
        have h' := congrArg rawTag h
        simp [fromU32, fromVoid, Value.Tag.u32Val, Value.Tag.void] at h'
      simp [optionResult, ne, tryU32_fromU32, conversion]
  · cases x <;> rfl
  · cases x with
    | none => exact (ValCodec.guest_roundtrip u32Option none (f := f) rfl).1
    | some a => exact (ValCodec.guest_roundtrip u32Option (some (UInt32.ofBitVec a.bv)) (f := f) rfl).1


/- The universal environment parameter has an inhabitant. Giving every
operation a failing interpretation suffices because the tested conversions
do not dispatch to the environment. -/
set_option maxHeartbeats 1500000 in
theorem witnessed : Nonempty (soroban_env_common.env.Env Unit Unit) := by
  constructor
  constructor
  all_goals first | (intros; exact .fail .panic) | constructor
  all_goals first | (intros; exact .fail .panic) | constructor
  all_goals intros; exact .fail .panic


/-- The production Option branches, for any element implementation, even
one returning a Rust error or failing in the outer Aeneas result. -/
theorem option_encode_generic {T D : Type}
    (inner : soroban_env_common.convert.TryIntoVal T E Val D Err) (x : Option T) :
    Val.Insts.Soroban_env_commonConvertTryFromValEOptionClause1_ErrorClause0_Clause0_Error.try_from_val
      api inner env x =
      match x with
      | none => .ok (.Ok ⟨fromVoid⟩)
      | some v => inner.try_into_val v env := by
  have v : Val.VOID = .ok ⟨fromVoid⟩ := by rw [Val.VOID, packed_void]
  cases x <;> simp only [
    Val.Insts.Soroban_env_commonConvertTryFromValEOptionClause1_ErrorClause0_Clause0_Error.try_from_val,
    v, bind_ok, core.convert.IntoFrom.into, Val.Insts.CoreConvertFromVoid.from]

theorem option_decode_generic {T D : Type}
    (inner : soroban_env_common.convert.TryFromVal T E Val D Err) (w : Val) :
    core.option.Option.Insts.Soroban_env_commonConvertTryFromValEValClause1_ErrorClause0_Clause0_Error.try_from_val
      api inner env w =
      if w.bv = fromVoid then .ok (.Ok none)
      else (do
        let r ← inner.try_from_val env w
        match r with
        | .Ok v => .ok (.Ok (some v))
        | .Err e => .ok (.Err e)) := by
  simp only [
    core.option.Option.Insts.Soroban_env_commonConvertTryFromValEValClause1_ErrorClause0_Clause0_Error.try_from_val,
    is_void_iff, bind_ok, decide_eq_true_eq]
  split
  · rfl
  · congr 1
    funext r
    cases r <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, bind_ok]
    simp [Bind.bind]

open soroban_env_common.convert

/-- Compose the extracted Option methods with the element dictionaries.
The element must not encode to Void, which represents None. -/
def optionInto {T : Type} (inner : TryFromVal Val E T Unit Err) (x : Option T) :=
  soroban_sdk.env.IntoVal.Blanket.into_val api (soroban_sdk.env.FromVal.Blanket api
    (Val.Insts.Soroban_env_commonConvertTryFromValEOptionClause1_ErrorClause0_Clause0_Error
      api (TryIntoVal.Blanket api inner))) x env

def optionFrom {T : Type} (inner : TryFromVal T E Val Unit Err) (w : Val) :=
  core.option.Option.Insts.Soroban_env_commonConvertTryFromValEValClause1_ErrorClause0_Clause0_Error.try_from_val
    api inner env w

def elementInto {T : Type} (inner : TryFromVal Val E T Unit Err) (x : T) :=
  soroban_sdk.env.IntoVal.Blanket.into_val api (soroban_sdk.env.FromVal.Blanket api inner) x env

theorem option_some {T : Type} (inner : TryFromVal Val E T Unit Err) (x : T) :
    optionInto api env inner (some x) = elementInto api env inner x := by
  simp only [optionInto, elementInto, soroban_sdk.env.IntoVal.Blanket.into_val,
    soroban_sdk.env.FromVal.Blanket.from_val, option_encode_generic,
    TryIntoVal.Blanket.try_into_val]

theorem option_none {T : Type} (put : TryFromVal Val E T Unit Err) :
    optionInto api env put none = .ok ⟨fromVoid⟩ := by
  simp only [optionInto, soroban_sdk.env.IntoVal.Blanket.into_val,
    soroban_sdk.env.FromVal.Blanket.from_val, option_encode_generic, bind_ok]
  rfl

theorem option_refines {T B : Type} (put : TryFromVal Val E T Unit Err)
    (get : TryFromVal T E Val Unit Err) (c : ValCodec B) (model : T → B)
    (nonvoid : ∀ b, c.encode b ≠ .void)
    (h : Refines (elementInto api env put) (get.try_from_val env) c model) :
    Refines (optionInto api env put) (optionFrom api env get)
      (c.sdkOption nonvoid) (Option.map model) := by
  intro x f
  cases x with
  | none =>
    refine ⟨_, option_none api env put, ?_,
      rfl, (ValCodec.guest_roundtrip (c.sdkOption nonvoid) none (f := f) rfl).1⟩
    · simp [optionFrom, option_decode_generic]
  | some a =>
    obtain ⟨w, putOk, getOk, encoded, _⟩ := h a f
    have ne : w.bv ≠ fromVoid := by
      intro eq
      have admitted := GuestAbi.encode_admit encoded
      rw [eq] at admitted
      have void : GuestAbi.admit f fromVoid = .ok .void := rfl
      exact nonvoid _ (Except.ok.inj (admitted.symm.trans void))
    refine ⟨w, (option_some api env put a).trans putOk, ?_, encoded,
      (ValCodec.guest_roundtrip (c.sdkOption nonvoid) (some (model a)) encoded).1⟩
    simp only [optionFrom, option_decode_generic, ne, ite_false, getOk, bind_ok]

/-- Assemble the decoder dictionary from the extracted Env, ConversionError
instances and decoder method. This includes decoder methods that Aeneas
emitted directly without a standalone dictionary declaration. -/
def decoder {T : Type} (method : E → Val → Result (core.result.Result T Unit)) :
    TryFromVal T E Val Unit Err :=
  ⟨api, ConversionError.Insts.CoreFmtDebug,
    core.convert.IntoFrom soroban_env_common.error.Error.Insts.CoreConvertFromConversionError,
    method⟩

theorem sdk_option_bool :
    Refines (optionInto api env
        (Val.Insts.Soroban_env_commonConvertTryFromValEBoolConversionErrorClause0_Clause0_Error api))
      (optionFrom api env (decoder api (decode_bool api)))
      (ValCodec.bool.sdkOption (by intro b h; cases h)) (Option.map id) := by
  apply option_refines
  exact sdk_bool api env

theorem sdk_option_i32 :
    Refines (optionInto api env
        (Val.Insts.Soroban_env_commonConvertTryFromValEI32ConversionErrorClause0_Clause0_Error api))
      (optionFrom api env (decoder api (decode_i32 api)))
      (ValCodec.i32.sdkOption (by intro b h; cases h)) (Option.map (fun x => Int32.ofBitVec x.bv)) := by
  apply option_refines
  exact sdk_i32 api env

theorem sdk_option_u32_composed :
    Refines (encode_option api env) (decode_option api env)
      u32Option (Option.map (fun x => UInt32.ofBitVec x.bv)) :=
  option_refines api env
    (Val.Insts.Soroban_env_commonConvertTryFromValEU32ConversionErrorClause0_Clause0_Error api)
    (U32.Insts.Soroban_env_commonConvertTryFromValEValConversionErrorClause0_Clause0_Error api)
    ValCodec.u32 (fun x => UInt32.ofBitVec x.bv) (by intro x h; cases h) (sdk_u32 api env)

/-- Necessity at the extracted boundary. Every round-trippable Option
must exclude Void from the successful element encodings. -/
theorem option_requires_nonvoid {T B : Type} (put : TryFromVal Val E T Unit Err)
    (get : TryFromVal T E Val Unit Err) (c : ValCodec B) (model : Option T → B)
    (h : Refines (optionInto api env put) (optionFrom api env get) c model)
    (x : T) : elementInto api env put x ≠ .ok ⟨fromVoid⟩ := by
  intro bad
  obtain ⟨w, hw, decode, _⟩ := h (some x) {}
  rw [option_some, bad, Result.ok.injEq] at hw
  cases hw
  simp [optionFrom, option_decode_generic, Result.ok.injEq] at decode

theorem option_unit_collision :
    let put := Val.Insts.Soroban_env_commonConvertTryFromValETupleConversionErrorClause0_Clause0_Error api
    optionInto api env put (some ()) = optionInto api env put none := by
  dsimp only
  rw [option_some, option_none]
  exact into_unit api env ()

end SDKVal
#assert_module_standard_axioms
#audit_local_soroban_theorem SDKVal.packed_u
#emit_soroban_theorem_type SDKVal.packed_u
#audit_local_soroban_theorem SDKVal.get_major
#emit_soroban_theorem_type SDKVal.get_major
#audit_local_soroban_theorem SDKVal.mask
#emit_soroban_theorem_type SDKVal.mask
#audit_local_soroban_theorem SDKVal.get_tag
#emit_soroban_theorem_type SDKVal.get_tag
#audit_local_soroban_theorem SDKVal.packed_i
#emit_soroban_theorem_type SDKVal.packed_i
#audit_local_soroban_theorem SDKVal.packed_bool
#emit_soroban_theorem_type SDKVal.packed_bool
#audit_local_soroban_theorem SDKVal.packed_void
#emit_soroban_theorem_type SDKVal.packed_void
#audit_local_soroban_theorem SDKVal.is_void_iff
#emit_soroban_theorem_type SDKVal.is_void_iff
#audit_local_soroban_theorem SDKVal.matches_tag
#emit_soroban_theorem_type SDKVal.matches_tag
#audit_local_soroban_theorem SDKVal.unpacked_u
#emit_soroban_theorem_type SDKVal.unpacked_u
#audit_local_soroban_theorem SDKVal.unpacked_i
#emit_soroban_theorem_type SDKVal.unpacked_i
#audit_local_soroban_theorem SDKVal.unpacked_bool
#emit_soroban_theorem_type SDKVal.unpacked_bool
#audit_local_soroban_theorem SDKVal.unpacked_unit
#emit_soroban_theorem_type SDKVal.unpacked_unit
#audit_local_soroban_theorem SDKVal.into_u32
#emit_soroban_theorem_type SDKVal.into_u32
#audit_local_soroban_theorem SDKVal.into_i32
#emit_soroban_theorem_type SDKVal.into_i32
#audit_local_soroban_theorem SDKVal.into_bool
#emit_soroban_theorem_type SDKVal.into_bool
#audit_local_soroban_theorem SDKVal.into_unit
#emit_soroban_theorem_type SDKVal.into_unit
#audit_local_soroban_theorem SDKVal.into_option
#emit_soroban_theorem_type SDKVal.into_option
#audit_local_soroban_theorem SDKVal.unpacked_option
#emit_soroban_theorem_type SDKVal.unpacked_option
#audit_local_soroban_theorem SDKVal.conversion_error
#emit_soroban_theorem_type SDKVal.conversion_error
#audit_local_soroban_theorem SDKVal.sdk_u32
#emit_soroban_theorem_type SDKVal.sdk_u32
#audit_local_soroban_theorem SDKVal.sdk_i32
#emit_soroban_theorem_type SDKVal.sdk_i32
#audit_local_soroban_theorem SDKVal.sdk_bool
#emit_soroban_theorem_type SDKVal.sdk_bool
#audit_local_soroban_theorem SDKVal.sdk_unit
#emit_soroban_theorem_type SDKVal.sdk_unit
#audit_local_soroban_theorem SDKVal.sdk_option
#emit_soroban_theorem_type SDKVal.sdk_option
#audit_local_soroban_theorem SDKVal.witnessed
#emit_soroban_theorem_type SDKVal.witnessed
#audit_local_soroban_theorem SDKVal.option_encode_generic
#emit_soroban_theorem_type SDKVal.option_encode_generic
#audit_local_soroban_theorem SDKVal.option_decode_generic
#emit_soroban_theorem_type SDKVal.option_decode_generic
#audit_local_soroban_theorem SDKVal.option_some
#emit_soroban_theorem_type SDKVal.option_some
#audit_local_soroban_theorem SDKVal.option_none
#emit_soroban_theorem_type SDKVal.option_none
#audit_local_soroban_theorem SDKVal.option_refines
#emit_soroban_theorem_type SDKVal.option_refines
#audit_local_soroban_theorem SDKVal.sdk_option_bool
#emit_soroban_theorem_type SDKVal.sdk_option_bool
#audit_local_soroban_theorem SDKVal.sdk_option_i32
#emit_soroban_theorem_type SDKVal.sdk_option_i32
#audit_local_soroban_theorem SDKVal.sdk_option_u32_composed
#emit_soroban_theorem_type SDKVal.sdk_option_u32_composed
#audit_local_soroban_theorem SDKVal.option_requires_nonvoid
#emit_soroban_theorem_type SDKVal.option_requires_nonvoid
#audit_local_soroban_theorem SDKVal.option_unit_collision
#emit_soroban_theorem_type SDKVal.option_unit_collision
