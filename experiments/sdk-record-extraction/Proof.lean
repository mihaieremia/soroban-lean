import CodecProof
import Checked.Bound
import SorobanLean.ProofAudit
open Aeneas Aeneas.Std strict_registry
open soroban_env_common.val
namespace RecordProof
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
theorem callbacks_nonempty : Nonempty Calls := by
  constructor
  constructor <;> intros <;> exact .fail .panic

variable [api : Calls]
local notation "encode" => Val.Insts.Soroban_env_commonConvertTryFromValEnvPositionConversionErrorNever.try_from_val
local notation "dict" => soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
local notation "amount" => Val.Insts.Soroban_env_commonConvertTryFromValEI128ErrorClause0_Clause0_Error dict
local notation "address" => Val.Insts.Soroban_env_commonConvertTryFromValEnvAddressConversionErrorNever
local notation "time" => Val.Insts.Soroban_env_commonConvertTryFromValEU64ErrorClause0_Clause0_Error dict

theorem borrowed_position (env : soroban_sdk.env.Env) (v : Position) :
    Val.Insts.Soroban_env_commonConvertTryFromValEnvShared0PositionConversionErrorNever.try_from_val env v =
      encode env v := by rfl

theorem borrowed_key (env : soroban_sdk.env.Env) (v : DataKey) :
    Val.Insts.Soroban_env_commonConvertTryFromValEnvShared0DataKeyConversionErrorNever.try_from_val env v =
      Val.Insts.Soroban_env_commonConvertTryFromValEnvDataKeyConversionErrorNever.try_from_val env v := by rfl

theorem encode_fields (env : soroban_sdk.env.Env) (v : Position) (b o r t out : Val) (m : MapObject)
    (hb : Calls.external6 dict amount v.balance env = .ok (.Ok b))
    (ho : Calls.external6 dict address v.owner env = .ok (.Ok o))
    (hr : Calls.external6 dict amount v.rewards env = .ok (.Ok r))
    (ht : Calls.external6 dict time v.updated_at env = .ok (.Ok t))
    (hm : Calls.external238 env
      (Array.to_slice (Array.make 4#usize [toStr "balance", toStr "owner", toStr "rewards", toStr "updated_at"]))
      (Array.to_slice (Array.make 4#usize [b, o, r, t])) = .ok (.Ok m))
    (hv : core.convert.IntoFrom.into Val.Insts.CoreConvertFromMapObject m = .ok out) :
    encode env v = .ok (.Ok out) := by
  simp only [Val.Insts.Soroban_env_commonConvertTryFromValEnvPositionConversionErrorNever.try_from_val, hb, ho, hr, ht, hm, hv, bind_ok, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, lift]

theorem encode_map_failure (env : soroban_sdk.env.Env) (v : Position) (b o r t : Val) (e : Aeneas.Std.Error)
    (hb : Calls.external6 dict amount v.balance env = .ok (.Ok b))
    (ho : Calls.external6 dict address v.owner env = .ok (.Ok o))
    (hr : Calls.external6 dict amount v.rewards env = .ok (.Ok r))
    (ht : Calls.external6 dict time v.updated_at env = .ok (.Ok t))
    (hm : Calls.external238 env
      (Array.to_slice (Array.make 4#usize [toStr "balance", toStr "owner", toStr "rewards", toStr "updated_at"]))
      (Array.to_slice (Array.make 4#usize [b, o, r, t])) = .fail e) :
    encode env v = .fail e := by
  simp only [Val.Insts.Soroban_env_commonConvertTryFromValEnvPositionConversionErrorNever.try_from_val,
    hb, ho, hr, ht, hm, bind_ok, bind_fail, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, lift]

theorem encode_balance_failure (env : soroban_sdk.env.Env) (v : Position) (e : Aeneas.Std.Error)
    (bad : Calls.external6 dict amount v.balance env = .fail e) :
    encode env v = .fail e := by
  unfold Val.Insts.Soroban_env_commonConvertTryFromValEnvPositionConversionErrorNever.try_from_val
  rw [bad]
  simp only [bind_fail]

local notation "decode" => Position.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever.try_from_val
local notation "readAmount" => I128.Insts.Soroban_env_commonConvertTryFromValEValErrorClause0_Clause0_Error dict
local notation "readAddress" => soroban_sdk.address.Address.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever
local notation "readTime" => U64.Insts.Soroban_env_commonConvertTryFromValEValErrorClause0_Clause0_Error dict
local notation "keys" => Array.to_slice (Array.make 4#usize [toStr "balance", toStr "owner", toStr "rewards", toStr "updated_at"])

theorem decode_fields (env : soroban_sdk.env.Env) (v : Position) (b o r t input blank : Val)
    (m : MapObject) (z done : soroban_env_common.val.Void)
    (hz : Calls.external28 = .ok z)
    (hblank : Calls.external21 z = .ok blank)
    (hm : Calls.external22 input = .ok (.Ok m))
    (hs : Calls.external235 env m keys (Array.to_slice (Array.repeat 4#usize blank)) =
      .ok (.Ok done, Array.to_slice (Array.make 4#usize [b, o, r, t])))
    (hb : Calls.external6 dict readAmount b env = .ok (.Ok v.balance))
    (ho : Calls.external6 dict readAddress o env = .ok (.Ok v.owner))
    (hr : Calls.external6 dict readAmount r env = .ok (.Ok v.rewards))
    (ht : Calls.external6 dict readTime t env = .ok (.Ok v.updated_at)) :
    decode env input = .ok (.Ok v) := by
  have h0 : Array.index_usize (Array.from_slice (Array.repeat 4#usize blank)
      (Array.to_slice (Array.make 4#usize [b, o, r, t]))) 0#usize = .ok b := by rfl
  have h1 : Array.index_usize (Array.from_slice (Array.repeat 4#usize blank)
      (Array.to_slice (Array.make 4#usize [b, o, r, t]))) 1#usize = .ok o := by rfl
  have h2 : Array.index_usize (Array.from_slice (Array.repeat 4#usize blank)
      (Array.to_slice (Array.make 4#usize [b, o, r, t]))) 2#usize = .ok r := by rfl
  have h3 : Array.index_usize (Array.from_slice (Array.repeat 4#usize blank)
      (Array.to_slice (Array.make 4#usize [b, o, r, t]))) 3#usize = .ok t := by rfl
  simp only [Position.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever.try_from_val,
    Aeneas.Std.uncurry, Array.to_slice_mut, hz, hblank, hm, hs, h0, h1, h2, h3, hb, ho, hr, ht, bind_ok, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, lift]

open SorobanLean.Host SorobanLean.Host.GuestAbi
open SrblTypes

def project (v : Position) (a : StellarAsset.Address) : T_Position :=
  ⟨v.balance.bv, a, v.rewards.bv, UInt64.ofBitVec v.updated_at.bv⟩

/-- All component words are interpreted in one final frame. The map callback
    and scalar/address conversions are hypotheses, never host certificates. -/
theorem encode_refines (env : soroban_sdk.env.Env) (v : Position) (a : StellarAsset.Address)
    (f : Frame) (b o r t : Val)
    (hb : Calls.external6 dict amount v.balance env = .ok (.Ok b))
    (ho : Calls.external6 dict address v.owner env = .ok (.Ok o))
    (hr : Calls.external6 dict amount v.rewards env = .ok (.Ok r))
    (ht : Calls.external6 dict time v.updated_at env = .ok (.Ok t))
    (wb : admit f b.reprWord.bv = .ok (.int128 .signed v.balance.bv))
    (wo : admit f o.reprWord.bv = admit f v.owner.reprWord.bv)
    (owner : admit f v.owner.reprWord.bv = .ok a.value)
    (wr : admit f r.reprWord.bv = .ok (.int128 .signed v.rewards.bv))
    (wt : admit f t.reprWord.bv = .ok (.u64 v.updated_at.bv))
    (pack : ∀ w x y z : RuntimeVal,
        admit f b.reprWord.bv = .ok w → admit f o.reprWord.bv = .ok x →
        admit f r.reprWord.bv = .ok y → admit f t.reprWord.bv = .ok z →
        ∃ (m : MapObject) (out : Val), Calls.external238 env keys
          (Array.to_slice (Array.make 4#usize [b, o, r, t])) = .ok (.Ok m) ∧
          core.convert.IntoFrom.into Val.Insts.CoreConvertFromMapObject m = .ok out ∧
          admit f out.reprWord.bv = .ok (.map [
            (.symbol "balance".toUTF8, w), (.symbol "owner".toUTF8, x),
            (.symbol "rewards".toUTF8, y), (.symbol "updated_at".toUTF8, z)])) :
    ∃ out : Val, encode env v = .ok (.Ok out) ∧
      admit f out.reprWord.bv = .ok (T_Position.codec.encode (project v a)) ∧
      ∀ g, Extends f g → T_Position.codec.fromGuest g out.reprWord.bv = .ok (project v a) := by
  obtain ⟨m, out, hm, hv, ok⟩ := pack _ _ _ _ wb (wo.trans owner) wr wt
  have rep : admit f out.reprWord.bv = .ok (T_Position.codec.encode (project v a)) := ok
  refine ⟨out, encode_fields env v b o r t out m hb ho hr ht hm hv, rep, ?_⟩
  intro g growth
  rw [SorobanLean.SDK.StorageCodecs.ValCodec.fromGuest, growth.admit rep]
  exact T_Position.codec.roundtrip _

end RecordProof

#audit_local_soroban_theorem RecordProof.callbacks_nonempty
#emit_soroban_theorem_type RecordProof.callbacks_nonempty
#audit_local_soroban_theorem RecordProof.borrowed_position
#emit_soroban_theorem_type RecordProof.borrowed_position
#audit_local_soroban_theorem RecordProof.borrowed_key
#emit_soroban_theorem_type RecordProof.borrowed_key
#audit_local_soroban_theorem RecordProof.encode_fields
#emit_soroban_theorem_type RecordProof.encode_fields
#audit_local_soroban_theorem RecordProof.encode_map_failure
#emit_soroban_theorem_type RecordProof.encode_map_failure
#audit_local_soroban_theorem RecordProof.encode_balance_failure
#emit_soroban_theorem_type RecordProof.encode_balance_failure
#audit_local_soroban_theorem RecordProof.decode_fields
#emit_soroban_theorem_type RecordProof.decode_fields
#audit_local_soroban_theorem RecordProof.encode_refines
#emit_soroban_theorem_type RecordProof.encode_refines
#assert_module_standard_axioms
