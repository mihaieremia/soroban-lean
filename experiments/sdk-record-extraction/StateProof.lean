import Proof
import SorobanLean.SDK.OrderedWrites
import SorobanLean.SDK.CollectionCodecs

namespace RecordProof.Ledger
open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.TypedStorage SorobanLean.SDK.StorageCodecs SrblTypes

def accounts (ctx : Context) : Cell T_DataKey (OrderedMap ValCodec.address T_Position) :=
  ⟨ctx, .persistent, T_DataKey.codec.toKeyCodec,
    ValCodec.sdkMap ValCodec.address T_Position.codec, .v_Accounts⟩

def supply (ctx : Context) : Cell T_DataKey (BitVec 128) :=
  ⟨ctx, .persistent, T_DataKey.codec.toKeyCodec, ValCodec.i128Bits, .v_TotalSupply⟩

def emptyAccounts : OrderedMap ValCodec.address T_Position := ⟨[], by decide⟩

theorem distinct (ctx : Context) : (accounts ctx).slot ≠ (supply ctx).slot := by
  intro eq
  have bad : T_DataKey.v_Accounts = .v_TotalSupply :=
    T_DataKey.codec.injective (congrArg Storage.Slot.key eq)
  cases bad

def initializeLedger (ctx : Context) := writePair (accounts ctx) emptyAccounts (supply ctx) 0

open Aeneas Aeneas.Std strict_registry soroban_env_common.val
open soroban_sdk.storage soroban_env_common.storage_type
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
variable [Calls]
local notation "dict" => soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever
local notation "address" => Val.Insts.Soroban_env_commonConvertTryFromValEnvAddressConversionErrorNever
local notation "readAddress" => soroban_sdk.address.Address.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever
local notation "intoAddr" => soroban_sdk.env.IntoVal.Blanket dict (soroban_sdk.env.FromVal.Blanket dict address)
local notation "positionDict" => Val.Insts.Soroban_env_commonConvertTryFromValEnvPositionConversionErrorNever
local notation "fromPos" => Position.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever
local notation "intoPos" => soroban_sdk.env.IntoVal.Blanket dict (soroban_sdk.env.FromVal.Blanket dict positionDict)
local notation "intoKey" => soroban_sdk.env.IntoVal.Blanket dict (soroban_sdk.env.FromVal.Blanket dict
    Val.Insts.Soroban_env_commonConvertTryFromValEnvDataKeyConversionErrorNever)
local notation "intoMap" => soroban_sdk.env.IntoVal.Blanket dict (soroban_sdk.env.FromVal.Blanket dict
    (Val.Insts.Soroban_env_commonConvertTryFromValEnvMapNeverNever intoAddr readAddress intoPos fromPos))
local notation "intoSupply" => soroban_sdk.env.IntoVal.Blanket dict (soroban_sdk.env.FromVal.Blanket dict
    (Val.Insts.Soroban_env_commonConvertTryFromValEI128ErrorClause0_Clause0_Error dict))
local notation "newAccounts" => soroban_sdk.map.Map.new intoAddr readAddress intoPos fromPos

/-- The SDK callback is pure. Its result has to agree with the ledger
transition at this particular program point. No error classification is inferred. -/
def PutAgrees (err : HostError → Aeneas.Std.Error) (p : Persistent) (key value : Val)
    (out : Except HostError State) : Prop :=
  match out with
  | .ok _ => ∃ done, Calls.putData p.storage.env key value StorageType.Persistent = .ok (.Ok done)
  | .error e => Calls.putData p.storage.env key value StorageType.Persistent = .fail (err e)

open SorobanLean.Host.GuestAbi

/-- Interpret the actual argument words at the point of each write. This
relation is still conditional on guest admission and host response agreement. -/
def RawPut (ctx : Context) (before : State) (err : HostError → Aeneas.Std.Error)
    (p : Persistent) (frame : Frame) (key value : Val) : Prop :=
  ∀ k v, admit frame key.reprWord.bv = .ok k → admit frame value.reprWord.bv = .ok v →
    PutAgrees err p key value (putContractData ctx before .persistent k v)

theorem initialize_refines (ctx : Context) (before : State)
    (err : HostError → Aeneas.Std.Error)
    (env : soroban_sdk.env.Env) (s : Storage) (p : Persistent) (map : Accounts)
    (created : newAccounts env = .ok map)
    (store : Calls.storage env = .ok s)
    (persistent : Storage.persistent s = .ok p)
    (ka wa kt wt : Val)
    (ha : (intoKey).into_val DataKey.Accounts p.storage.env = .ok ka)
    (ma : (intoMap).into_val map p.storage.env = .ok wa)
    (f g : Frame)
    (keyA : admit f ka.reprWord.bv = .ok (T_DataKey.codec.encode .v_Accounts))
    (valA : admit f wa.reprWord.bv = .ok (.map []))
    (first : RawPut ctx before err p f ka wa)
    (rest : ∀ mid, (accounts ctx).put emptyAccounts before = .ok mid →
      (intoKey).into_val DataKey.TotalSupply p.storage.env = .ok kt ∧
      (intoSupply).into_val 0#i128 p.storage.env = .ok wt ∧
      admit g kt.reprWord.bv = .ok (T_DataKey.codec.encode .v_TotalSupply) ∧
      admit g wt.reprWord.bv = .ok (ValCodec.i128Bits.encode 0) ∧
      RawPut ctx mid err p g kt wt) :
    match runTx (initializeLedger ctx) before with
    | (.ok (), after) => Registry.initialize env = .ok () ∧
        (accounts ctx).read after = .ok (some emptyAccounts) ∧
        (supply ctx).read after = .ok (some 0)
    | (.error e, after) => Registry.initialize env = .fail (err e) ∧
        after.store = before.store ∧ after.contractTtl = before.contractTtl := by
  have first : PutAgrees err p ka wa ((accounts ctx).put emptyAccounts before) :=
    first _ _ keyA valA
  unfold initializeLedger
  cases h : (accounts ctx).put emptyAccounts before with
  | error e =>
    rw [pair_first_failure _ _ _ _ h]
    rw [h] at first
    exact ⟨initialize_accounts_failure env s p map created store persistent ka wa ha ma (err e) first,
      rfl, rfl⟩
  | ok mid =>
    rw [h] at first
    obtain ⟨done, pa⟩ := first
    obtain ⟨ht, mt, keyT, valT, raw⟩ := rest mid h
    have second : PutAgrees err p kt wt ((supply ctx).put 0 mid) := raw _ _ keyT valT
    cases k : (supply ctx).put 0 mid with
    | error e =>
      rw [k] at second
      obtain ⟨run, rollback⟩ := pair_second_failure _ _ _ _ h k
      rw [run]
      exact ⟨initialize_supply_failure env s p map created store persistent ka wa kt wt done
        ha ma pa ht mt (err e) second, rollback⟩
    | ok after =>
      rw [k] at second
      obtain ⟨done', pt⟩ := second
      obtain ⟨run, readSupply, readAccounts, _⟩ :=
        pair_commit (M := Unit) (U := Unit) _ _ _ _ h k
      rw [run]
      exact ⟨initialize_success env s p map created store persistent ka wa kt wt done
        ha ma pa ht mt done' pt, readAccounts (distinct ctx), readSupply⟩

end RecordProof.Ledger
#audit_local_soroban_theorem RecordProof.Ledger.distinct
#emit_soroban_theorem_type RecordProof.Ledger.distinct
#audit_local_soroban_theorem RecordProof.Ledger.initialize_refines
#emit_soroban_theorem_type RecordProof.Ledger.initialize_refines
#assert_module_standard_axioms
