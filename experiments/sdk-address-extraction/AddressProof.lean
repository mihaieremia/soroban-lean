import Addr.Funs
import SorobanLean.SDK.ObjectFrame

namespace AddressProof
open Aeneas Aeneas.Std val_proofs
open val_proofs.soroban_env_common.val
open SorobanLean.Host.Value

set_option maxRecDepth 4096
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

theorem matches_tag (x : U64) (t : soroban_env_common.val.Tag) :
    Val.has_tag x t = .ok (decide (rawTag x.bv = (read_discriminant t).bv)) := by
  simp only [Val.has_tag, get_tag, bind_ok, lift, UScalar.eq_equiv_bv_eq, UScalar.cast_bv_eq,
    UScalarTy.U8_numBits_eq, BitVec.setWidth_eq]

abbrev Env := soroban_sdk.env.Env
abbrev Address := soroban_sdk.address.Address

theorem clone (env : Env) :
    soroban_sdk.env.Env.Insts.CoreCloneClone.clone env = .ok env := by
  simp only [soroban_sdk.env.Env.Insts.CoreCloneClone.clone,
    soroban_env_guest.guest.Guest.Insts.CoreCloneClone.clone, bind_ok]

theorem encode_exact (env : Env) (a : Address) :
    encode env a = .ok (.Ok a.obj) := by
  simp only [encode,
    Val.Insts.Soroban_env_commonConvertTryFromValEnvAddressConversionErrorNever.try_from_val,
    soroban_sdk.address.Address.to_val, AddressObject.to_val, bind_ok]

theorem object_exact (x : U64) :
    AddressObject.Insts.CoreConvertTryFromValConversionError.try_from x =
      .ok (if rawTag x.bv = 77 then .Ok x else .Err ()) := by
  simp only [AddressObject.Insts.CoreConvertTryFromValConversionError.try_from,
    AddressObject.Insts.Soroban_env_commonValValConvertConversionError.try_convert,
    AddressObject.Insts.Soroban_env_commonValValConvertConversionError.is_val_type,
    AddressObject.Insts.Soroban_env_commonValValConvertConversionError.unchecked_from_val,
    matches_tag, bind_ok, decide_eq_true_eq,
    show (read_discriminant Tag.AddressObject).bv = 77 by rfl]
  split <;> simp only [bind_ok]

theorem decode_exact (env : Env) (x : U64) :
    decode env x = .ok (if rawTag x.bv = 77 then .Ok ⟨env, x⟩ else .Err ()) := by
  simp only [decode,
    soroban_sdk.address.Address.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever.try_from_val,
    AddressObject.Insts.Soroban_env_commonConvertTryFromValEValConversionErrorClause0_Clause0_Error.try_from_val,
    object_exact, bind_ok]
  split <;> simp only [core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from, soroban_env_common.convert.TryIntoVal.Blanket.try_into_val,
    soroban_sdk.address.Address.Insts.Soroban_env_commonConvertTryFromValEnvAddressObjectNeverNever.try_from_val,
    soroban_sdk.address.Address.unchecked_new, clone,
    core.result.ResultTNever.Insts.Soroban_sdkUnwrapUnwrapInfallible.unwrap_infallible,
    bind_ok]

  simp [Bind.bind]


open SorobanLean.Host SorobanLean.Host.GuestAbi SorobanLean.SDK.StorageCodecs

/-- The SDK decoder only tests the tag. Guest admission supplies the payload. -/
theorem admitted {f : Frame} {w : Word} {a : StellarAsset.Address} (env : Env)
    (ok : ValCodec.address.fromGuest f w = .ok a) :
    val_proofs.decode env ⟨w⟩ = .ok (.Ok ⟨env, ⟨w⟩⟩) ∧
    val_proofs.encode env ⟨env, ⟨w⟩⟩ = .ok (.Ok ⟨w⟩) ∧
    ∀ g, Extends f g → ValCodec.address.fromGuest g w = .ok a := by
  have raw := (ValCodec.address.fromGuest_exact ValCodec.address_exact f w a).mp ok
  have tag := address_tag (a := a) raw
  refine ⟨?_, encode_exact _ _, fun g h =>
    (ValCodec.address.fromGuest_exact ValCodec.address_exact g w a).mpr (h.admit raw)⟩
  rw [decode_exact]
  simp [tag]

theorem allocation (a : StellarAsset.Address) (f : Frame) :
    (∃ w g, GuestAbi.encode f (ValCodec.address.encode a) = .ok (w, g)) ↔
      f.objects.length < 2^31 ∧ f.relative.length < 2^31 := by
  have boxed : GuestAbi.encode f (ValCodec.address.encode a) = box f a.value := by
    cases a <;> rfl
  have tag : (objectTag a.value).isObject = true := by cases a <;> rfl
  simp [boxed, box_success_iff, tag]

theorem roundtrip (env : Env) (a : StellarAsset.Address) (f : Frame)
    (obj : f.objects.length < 2^31) (rel : f.relative.length < 2^31) :
    ∃ w g, GuestAbi.encode f (ValCodec.address.encode a) = .ok (w, g) ∧
      Extends f g ∧ val_proofs.decode env ⟨w⟩ = .ok (.Ok ⟨env, ⟨w⟩⟩) ∧
      val_proofs.encode env ⟨env, ⟨w⟩⟩ = .ok (.Ok ⟨w⟩) ∧
      ∀ h, Extends g h → ValCodec.address.fromGuest h w = .ok a := by
  obtain ⟨w, g, ok⟩ := (allocation a f).mpr ⟨obj, rel⟩
  obtain ⟨guest, ext⟩ := ValCodec.guest_roundtrip ValCodec.address a ok
  exact ⟨w, g, ok, ext, admitted env guest⟩

theorem tag_alone (env : Env) :
    val_proofs.decode env ⟨77⟩ = .ok (.Ok ⟨env, ⟨77⟩⟩) ∧
    ValCodec.address.fromGuest {} 77 = .error .invalidValue := by
  rw [decode_exact]
  exact ⟨rfl, rfl⟩

/-- A generated address codec must agree with the extracted SDK at every
admitted word and support every allocation with sufficient table space. -/
def Refines (c : ValCodec StellarAsset.Address) : Prop :=
  (∀ env f w a, c.fromGuest f w = .ok a →
    val_proofs.decode env ⟨w⟩ = .ok (.Ok ⟨env, ⟨w⟩⟩) ∧
    val_proofs.encode env ⟨env, ⟨w⟩⟩ = .ok (.Ok ⟨w⟩) ∧
    ∀ g, Extends f g → c.fromGuest g w = .ok a) ∧
  (∀ (a : StellarAsset.Address) (f : Frame),
    f.objects.length < 2^31 → f.relative.length < 2^31 →
    ∃ w g, GuestAbi.encode f (c.encode a) = .ok (w, g) ∧ Extends f g ∧ c.fromGuest g w = .ok a)

theorem sdk_address : Refines ValCodec.address := by
  refine ⟨fun env _ _ _ ok => admitted env ok, ?_⟩
  intro a f obj rel
  obtain ⟨w, g, ok⟩ := (allocation a f).mpr ⟨obj, rel⟩
  obtain ⟨guest, ext⟩ := ValCodec.guest_roundtrip ValCodec.address a ok
  exact ⟨w, g, ok, ext, guest⟩

end AddressProof
#assert_module_standard_axioms
#audit_local_soroban_theorem AddressProof.mask
#emit_soroban_theorem_type AddressProof.mask
#audit_local_soroban_theorem AddressProof.get_tag
#emit_soroban_theorem_type AddressProof.get_tag
#audit_local_soroban_theorem AddressProof.matches_tag
#emit_soroban_theorem_type AddressProof.matches_tag
#audit_local_soroban_theorem AddressProof.clone
#emit_soroban_theorem_type AddressProof.clone
#audit_local_soroban_theorem AddressProof.encode_exact
#emit_soroban_theorem_type AddressProof.encode_exact
#audit_local_soroban_theorem AddressProof.object_exact
#emit_soroban_theorem_type AddressProof.object_exact
#audit_local_soroban_theorem AddressProof.decode_exact
#emit_soroban_theorem_type AddressProof.decode_exact
#audit_local_soroban_theorem AddressProof.admitted
#emit_soroban_theorem_type AddressProof.admitted
#audit_local_soroban_theorem AddressProof.allocation
#emit_soroban_theorem_type AddressProof.allocation
#audit_local_soroban_theorem AddressProof.roundtrip
#emit_soroban_theorem_type AddressProof.roundtrip
#audit_local_soroban_theorem AddressProof.tag_alone
#emit_soroban_theorem_type AddressProof.tag_alone
#audit_local_soroban_theorem AddressProof.sdk_address
#emit_soroban_theorem_type AddressProof.sdk_address
