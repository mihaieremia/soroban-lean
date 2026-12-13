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
local notation "tryInto" => soroban_env_common.convert.TryIntoVal.Blanket.try_into_val
local notation "publishResult" => soroban_sdk.into_val_for_contract_fn.IntoValForContractFn.Blanket.into_val_for_contract_fn
local notation "parseArgument" => soroban_sdk.try_from_val_for_contract_fn.TryFromValForContractFn.Blanket.try_from_val_for_contract_fn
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
    (hb : tryInto dict amount v.balance env = .ok (.Ok b))
    (ho : tryInto dict address v.owner env = .ok (.Ok o))
    (hr : tryInto dict amount v.rewards env = .ok (.Ok r))
    (ht : tryInto dict time v.updated_at env = .ok (.Ok t))
    (hm : Calls.makeMap env
      (Array.to_slice (Array.make 4#usize [toStr "balance", toStr "owner", toStr "rewards", toStr "updated_at"]))
      (Array.to_slice (Array.make 4#usize [b, o, r, t])) = .ok (.Ok m))
    (hv : core.convert.IntoFrom.into Val.Insts.CoreConvertFromMapObject m = .ok out) :
    encode env v = .ok (.Ok out) := by
  simp only [Val.Insts.Soroban_env_commonConvertTryFromValEnvPositionConversionErrorNever.try_from_val, hb, ho, hr, ht, hm, hv, bind_ok, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, lift]

theorem encode_map_failure (env : soroban_sdk.env.Env) (v : Position) (b o r t : Val) (e : Aeneas.Std.Error)
    (hb : tryInto dict amount v.balance env = .ok (.Ok b))
    (ho : tryInto dict address v.owner env = .ok (.Ok o))
    (hr : tryInto dict amount v.rewards env = .ok (.Ok r))
    (ht : tryInto dict time v.updated_at env = .ok (.Ok t))
    (hm : Calls.makeMap env
      (Array.to_slice (Array.make 4#usize [toStr "balance", toStr "owner", toStr "rewards", toStr "updated_at"]))
      (Array.to_slice (Array.make 4#usize [b, o, r, t])) = .fail e) :
    encode env v = .fail e := by
  simp only [Val.Insts.Soroban_env_commonConvertTryFromValEnvPositionConversionErrorNever.try_from_val,
    hb, ho, hr, ht, hm, bind_ok, bind_fail, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, lift]

theorem encode_balance_failure (env : soroban_sdk.env.Env) (v : Position) (e : Aeneas.Std.Error)
    (bad : tryInto dict amount v.balance env = .fail e) :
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
    (hz : Calls.voidConstant = .ok z)
    (hblank : Calls.voidToVal z = .ok blank)
    (hm : Calls.asMap input = .ok (.Ok m))
    (hs : Calls.unpackSparse env m keys (Array.to_slice (Array.repeat 4#usize blank)) =
      .ok (.Ok done, Array.to_slice (Array.make 4#usize [b, o, r, t])))
    (hb : tryInto dict readAmount b env = .ok (.Ok v.balance))
    (ho : tryInto dict readAddress o env = .ok (.Ok v.owner))
    (hr : tryInto dict readAmount r env = .ok (.Ok v.rewards))
    (ht : tryInto dict readTime t env = .ok (.Ok v.updated_at)) :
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
    (hb : tryInto dict amount v.balance env = .ok (.Ok b))
    (ho : tryInto dict address v.owner env = .ok (.Ok o))
    (hr : tryInto dict amount v.rewards env = .ok (.Ok r))
    (ht : tryInto dict time v.updated_at env = .ok (.Ok t))
    (wb : admit f b.reprWord.bv = .ok (.int128 .signed v.balance.bv))
    (wo : admit f o.reprWord.bv = admit f v.owner.reprWord.bv)
    (owner : admit f v.owner.reprWord.bv = .ok a.value)
    (wr : admit f r.reprWord.bv = .ok (.int128 .signed v.rewards.bv))
    (wt : admit f t.reprWord.bv = .ok (.u64 v.updated_at.bv))
    (pack : ∀ w x y z : RuntimeVal,
        admit f b.reprWord.bv = .ok w → admit f o.reprWord.bv = .ok x →
        admit f r.reprWord.bv = .ok y → admit f t.reprWord.bv = .ok z →
        ∃ (m : MapObject) (out : Val), Calls.makeMap env keys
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

open SorobanLean.SDK.StorageCodecs

theorem decode_refines (env : soroban_sdk.env.Env) (v : Position) (b o r t input blank : Val)
    (m : MapObject) (z done : soroban_env_common.val.Void)
    (hz : Calls.voidConstant = .ok z)
    (hblank : Calls.voidToVal z = .ok blank)
    (hm : Calls.asMap input = .ok (.Ok m))
    (hs : Calls.unpackSparse env m keys (Array.to_slice (Array.repeat 4#usize blank)) =
      .ok (.Ok done, Array.to_slice (Array.make 4#usize [b, o, r, t])))
    (hb : tryInto dict readAmount b env = .ok (.Ok v.balance))
    (ho : tryInto dict readAddress o env = .ok (.Ok v.owner))
    (hr : tryInto dict readAmount r env = .ok (.Ok v.rewards))
    (ht : tryInto dict readTime t env = .ok (.Ok v.updated_at))
    (f : Frame) (a : StellarAsset.Address) (entries : SparseScan.Fields)
    (sorted : entries.Pairwise (fun i j => i.1 < j.1))
    (source : admit f input.reprWord.bv = .ok (.map (StructFields.symbols entries)))
    (scan : admitWords f [b.reprWord.bv, o.reprWord.bv, r.reprWord.bv, t.reprWord.bv] =
      .ok (SparseScan.scan T_Position.fields.keys entries))
    (wb : admit f b.reprWord.bv = .ok (.int128 .signed v.balance.bv))
    (wo : admit f o.reprWord.bv = admit f v.owner.reprWord.bv)
    (owner : admit f v.owner.reprWord.bv = .ok a.value)
    (wr : admit f r.reprWord.bv = .ok (.int128 .signed v.rewards.bv))
    (wt : admit f t.reprWord.bv = .ok (.u64 v.updated_at.bv)) :
    decode env input = .ok (.Ok v) ∧
      ∀ g, Extends f g → T_Position.codec.fromGuest g input.reprWord.bv = .ok (project v a) := by
  refine ⟨decode_fields env v b o r t input blank m z done hz hblank hm hs hb ho hr ht, ?_⟩
  intro g growth
  rw [ValCodec.fromGuest, growth.admit source]
  simp only [admitWords, wb, wo, owner, wr, wt, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Except.ok.injEq] at scan
  have unpack := T_Position.fields.decode_scan entries T_Position.sorted_fields sorted
  rw [← scan] at unpack
  change (T_Position.fields.decode (StructFields.symbols entries)).map
    (fun p => (⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩ : T_Position)) = _
  rw [← unpack]
  have ok := T_Position.fields.fromBuffer_encode (v.balance.bv, a, v.rewards.bv,
    UInt64.ofBitVec v.updated_at.bv, ())
  exact congrArg (fun x => Except.map (fun p =>
    (⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1⟩ : T_Position)) x) ok

theorem decode_map_error (env : soroban_sdk.env.Env) (input blank : Val)
    (z : soroban_env_common.val.Void)
    (hz : Calls.voidConstant = .ok z)
    (hblank : Calls.voidToVal z = .ok blank)
    (hm : Calls.asMap input = .ok (.Err ())) :
    decode env input = .ok (.Err ()) := by
  simp only [Position.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever.try_from_val,
    hz, hblank, hm, Bind.bind, bind_ok, core.convert.FromSame.from, core.result.Result.map_err,
    TryFromValPositionEnvValConversionErrorNever.try_from_val.closure.Insts.CoreOpsFunctionFnOnceTupleConversionErrorConversionError.call_once,
    core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem decode_unpack_failure (env : soroban_sdk.env.Env) (input blank : Val)
    (m : MapObject) (z : soroban_env_common.val.Void) (e : Aeneas.Std.Error)
    (hz : Calls.voidConstant = .ok z)
    (hblank : Calls.voidToVal z = .ok blank)
    (hm : Calls.asMap input = .ok (.Ok m))
    (hs : Calls.unpackSparse env m keys (Array.to_slice (Array.repeat 4#usize blank)) = .fail e) :
    decode env input = .fail e := by
  simp only [Position.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever.try_from_val,
    Aeneas.Std.uncurry, Array.to_slice_mut, hz, hblank, hm, hs, bind_ok, bind_fail, core.result.Result.map_err,
    core.result.Result.Insts.CoreOpsTry.branch, lift]

local notation "keyEncode" => Val.Insts.Soroban_env_commonConvertTryFromValEnvDataKeyConversionErrorNever.try_from_val
local notation "tupleDict" =>
  Val.Insts.Soroban_env_commonConvertTryFromValETupleT0ErrorClause0_Clause0_Error dict
    (soroban_env_common.convert.TryIntoVal.Blanket dict
      (Val.Insts.Soroban_env_commonConvertTryFromValEValConversionErrorClause0_Clause0_Error dict))

def keyName : DataKey → Str
  | .Accounts => toStr "Accounts"
  | .TotalSupply => toStr "TotalSupply"

def keyBytes : DataKey → ByteArray
  | .Accounts => "Accounts".toUTF8
  | .TotalSupply => "TotalSupply".toUTF8

def projectKey : DataKey → T_DataKey
  | .Accounts => .v_Accounts
  | .TotalSupply => .v_TotalSupply

theorem key_encode_fields (env : soroban_sdk.env.Env) (k : DataKey) (s : soroban_sdk.symbol.Symbol)
    (tag out : Val)
    (hs : Calls.makeSymbol env (keyName k) = .ok (.Ok s))
    (ht : Calls.symbolVal s = .ok tag)
    (ho : tryInto dict tupleDict tag env = .ok (.Ok out)) :
    keyEncode env k = .ok (.Ok out) := by
  cases k <;> simp only [keyName] at hs <;>
    simp only [Val.Insts.Soroban_env_commonConvertTryFromValEnvDataKeyConversionErrorNever.try_from_val,
      hs, ht, ho, bind_ok, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.map_err]

theorem key_symbol_error (env : soroban_sdk.env.Env) (k : DataKey)
    (hs : Calls.makeSymbol env (keyName k) = .ok (.Err ())) :
    keyEncode env k = .ok (.Err ()) := by
  cases k <;> simp only [keyName] at hs <;>
    simp only [Val.Insts.Soroban_env_commonConvertTryFromValEnvDataKeyConversionErrorNever.try_from_val,
      hs, Bind.bind, bind_ok, core.convert.FromSame.from, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]

theorem key_encode_refines (env : soroban_sdk.env.Env) (k : DataKey) (s : soroban_sdk.symbol.Symbol)
    (tag out : Val) (f : Frame)
    (hs : Calls.makeSymbol env (keyName k) = .ok (.Ok s))
    (ht : Calls.symbolVal s = .ok tag)
    (ho : tryInto dict tupleDict tag env = .ok (.Ok out))
    (symbol : admit f tag.reprWord.bv = .ok (.symbol (keyBytes k)))
    (tuple : ∀ x, admit f tag.reprWord.bv = .ok x →
      admit f out.reprWord.bv = .ok (.vector [x])) :
    keyEncode env k = .ok (.Ok out) ∧
      admit f out.reprWord.bv = .ok (T_DataKey.codec.encode (projectKey k)) ∧
      ∀ g, Extends f g → T_DataKey.codec.fromGuest g out.reprWord.bv = .ok (projectKey k) := by
  have rep : admit f out.reprWord.bv = .ok (T_DataKey.codec.encode (projectKey k)) := by
    cases k <;> exact tuple _ symbol
  refine ⟨key_encode_fields env k s tag out hs ht ho, rep, ?_⟩
  intro g growth
  rw [ValCodec.fromGuest, growth.admit rep]
  exact T_DataKey.codec.roundtrip _

omit api in
theorem distinct_key_words {f g : Frame} {w v : Val} (growth : Extends f g)
    (hw : admit f w.reprWord.bv = .ok (T_DataKey.codec.encode (projectKey .Accounts)))
    (hv : admit g v.reprWord.bv = .ok (T_DataKey.codec.encode (projectKey .TotalSupply))) :
    w.reprWord.bv ≠ v.reprWord.bv := by
  intro eq
  have admitted := growth.admit hw
  rw [eq, hv] at admitted
  have same := T_DataKey.codec.injective (Except.ok.inj admitted)
  cases same

abbrev Accounts := soroban_sdk.map.Map soroban_sdk.address.Address Position
local notation "debugCE" => ConversionError.Insts.CoreFmtDebug
local notation "intoAddr" => soroban_sdk.env.IntoVal.Blanket dict (soroban_sdk.env.FromVal.Blanket dict address)
local notation "positionDict" => Val.Insts.Soroban_env_commonConvertTryFromValEnvPositionConversionErrorNever
local notation "fromPos" => Position.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever
local notation "intoPos" => soroban_sdk.env.IntoVal.Blanket dict (soroban_sdk.env.FromVal.Blanket dict positionDict)
local notation "intoKey" => soroban_sdk.env.IntoVal.Blanket dict (soroban_sdk.env.FromVal.Blanket dict
    Val.Insts.Soroban_env_commonConvertTryFromValEnvDataKeyConversionErrorNever)
local notation "intoOptional" => soroban_sdk.env.IntoVal.Blanket dict (soroban_sdk.env.FromVal.Blanket dict
    (Val.Insts.Soroban_env_commonConvertTryFromValEOptionClause1_ErrorClause0_Clause0_Error dict
      (soroban_env_common.convert.TryIntoVal.Blanket dict positionDict)))

noncomputable def loadAccounts (p : soroban_sdk.storage.Persistent) : Result (Option Accounts) :=
  soroban_sdk.storage.Persistent.get debugCE intoKey
    (soroban_sdk.map.Map.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever
      intoAddr readAddress intoPos fromPos) p DataKey.Accounts

noncomputable def lookup (map : Accounts) (owner : soroban_sdk.address.Address) : Result (Option Position) :=
  soroban_sdk.map.Map.get intoAddr readAddress intoPos fromPos map owner

theorem read_present (env : soroban_sdk.env.Env) (owner : soroban_sdk.address.Address)
    (s : soroban_sdk.storage.Storage) (p : soroban_sdk.storage.Persistent) (map : Accounts)
    (store : Calls.storage env = .ok s) (persistent : soroban_sdk.storage.Storage.persistent s = .ok p)
    (get : loadAccounts p = .ok (some map)) :
    Registry.read env owner = lookup map owner := by
  unfold loadAccounts at get
  simp only [Registry.read, store, persistent, get, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, lookup]

theorem read_missing (env : soroban_sdk.env.Env) (owner : soroban_sdk.address.Address)
    (s : soroban_sdk.storage.Storage) (p : soroban_sdk.storage.Persistent)
    (store : Calls.storage env = .ok s) (persistent : soroban_sdk.storage.Storage.persistent s = .ok p)
    (get : loadAccounts p = .ok none) :
    Registry.read env owner = .ok none := by
  unfold loadAccounts at get
  simp only [Registry.read, store, persistent, get, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem read_storage_failure (env : soroban_sdk.env.Env) (owner : soroban_sdk.address.Address)
    (s : soroban_sdk.storage.Storage) (p : soroban_sdk.storage.Persistent) (e : Aeneas.Std.Error)
    (store : Calls.storage env = .ok s) (persistent : soroban_sdk.storage.Storage.persistent s = .ok p)
    (get : loadAccounts p = .fail e) :
    Registry.read env owner = .fail e := by
  unfold loadAccounts at get
  simp only [Registry.read, store, persistent, get, bind_ok, bind_fail]

theorem dispatch_read (env cloned : soroban_sdk.env.Env) (arg : Val) (owner : soroban_sdk.address.Address)
    (result : Option Position)
    (current : Calls.currentEnv = .ok env) (copy : Calls.cloneEnv env = .ok cloned)
    (convert : parseArgument dict readAddress env arg = .ok (.Ok owner))
    (unwrap : Calls.unwrapResult debugCE (.Ok owner) = .ok owner)
    (run : Registry.read cloned owner = .ok result) :
    __Registry__read__invoke_raw_extern arg = publishResult intoOptional result env := by
  simp only [__Registry__read__invoke_raw_extern, __Registry__read__invoke_raw,
    current, copy, convert, unwrap, run, bind_ok]

theorem dispatch_read_failure (env cloned : soroban_sdk.env.Env) (arg : Val)
    (owner : soroban_sdk.address.Address) (e : Aeneas.Std.Error)
    (current : Calls.currentEnv = .ok env) (copy : Calls.cloneEnv env = .ok cloned)
    (convert : parseArgument dict readAddress env arg = .ok (.Ok owner))
    (unwrap : Calls.unwrapResult debugCE (.Ok owner) = .ok owner)
    (run : Registry.read cloned owner = .fail e) :
    __Registry__read__invoke_raw_extern arg = .fail e := by
  simp only [__Registry__read__invoke_raw_extern, __Registry__read__invoke_raw,
    current, copy, convert, unwrap, run, bind_ok, bind_fail]

/-- The SDK callback facts used by the extracted read body. In the first
case the lookup itself can return either a position or None. -/
def ReadStorage (owner : soroban_sdk.address.Address) (p : soroban_sdk.storage.Persistent)
    (answer : Option Position) : Prop :=
  (∃ map : Accounts, loadAccounts p = .ok (some map) ∧
    lookup map owner = .ok answer) ∨
  (loadAccounts p = .ok none ∧ answer = none)

theorem publish_some (env : soroban_sdk.env.Env) (v : Position) :
    publishResult intoOptional (some v) env =
      (do
        let r ← encode env v
        Calls.unwrapResult debugCE r) := by rfl

theorem publish_none (env : soroban_sdk.env.Env) :
    publishResult intoOptional (none : Option Position) env =
      (do
        let r ← (do
          let z ← Calls.voidConstant
          let w ← Calls.fromVoid z
          pure (core.result.Result.Ok w : core.result.Result Val ConversionError))
        Calls.unwrapResult debugCE r) := by rfl

theorem publish_some_failure (env : soroban_sdk.env.Env) (v : Position) (e : Aeneas.Std.Error)
    (bad : encode env v = .fail e) :
    publishResult intoOptional (some v) env = .fail e := by
  rw [publish_some, bad]
  simp only [Bind.bind, bind_fail]

theorem publish_some_error (env : soroban_sdk.env.Env) (v : Position)
    (bad : encode env v = .ok (.Err ())) :
    publishResult intoOptional (some v) env =
      Calls.unwrapResult debugCE (.Err () : core.result.Result Val ConversionError) := by
  rw [publish_some, bad]
  simp only [Bind.bind, bind_ok]

/-- Only per-invocation Void, unwrap, encoder and representation facts remain. -/
def OutputFacts (env : soroban_sdk.env.Env) (f : Frame) (out : Val) :
    Option Position → Option T_Position → Prop
  | none, none => (∃ z, Calls.voidConstant = .ok z ∧ Calls.fromVoid z = .ok out) ∧
                    out.reprWord.bv = SorobanLean.Host.Value.fromVoid
  | some v, some x =>
      encode env v = .ok (.Ok out) ∧ admit f out.reprWord.bv = .ok (T_Position.codec.encode x) ∧
      ∃ a : StellarAsset.Address, admit f v.owner.reprWord.bv = .ok a.value ∧ x = project v a
  | _, _ => False

theorem output_facts (env : soroban_sdk.env.Env) (f : Frame) (out : Val)
    (result : Option Position) (x : Option T_Position) (facts : OutputFacts env f out result x)
    (unwrap : Calls.unwrapResult debugCE (.Ok out) = .ok out) :
    publishResult intoOptional result env = .ok out ∧
    admit f out.reprWord.bv = .ok (F_read.output_0.encode x) := by
  cases result <;> cases x <;> simp only [OutputFacts] at facts
  · obtain ⟨⟨z, hz, hw⟩, rep⟩ := facts
    constructor
    · rw [publish_none]
      simp only [hz, hw, Bind.bind, Pure.pure, bind_ok, unwrap]
    · rw [rep]; rfl
  · refine ⟨?_, facts.2.1⟩
    rw [publish_some, facts.1]
    simp only [Bind.bind, bind_ok, unwrap]

theorem read_abi (env cloned : soroban_sdk.env.Env) (arg out : Val)
    (owner : soroban_sdk.address.Address) (a : StellarAsset.Address)
    (s : soroban_sdk.storage.Storage) (p : soroban_sdk.storage.Persistent)
    (answer : Option Position) (x : Option T_Position) (f : Frame)
    (current : Calls.currentEnv = .ok env) (copy : Calls.cloneEnv env = .ok cloned)
    (convert : parseArgument dict readAddress env arg = .ok (.Ok owner))
    (unwrap : Calls.unwrapResult debugCE (.Ok owner) = .ok owner)
    (same : owner.reprWord.bv = arg.reprWord.bv)
    (input : admit f owner.reprWord.bv = .ok a.value)
    (store : Calls.storage cloned = .ok s) (persistent : soroban_sdk.storage.Storage.persistent s = .ok p)
    (storage : ReadStorage owner p answer) (output : OutputFacts env f out answer x)
    (unwrapOut : Calls.unwrapResult debugCE (.Ok out) = .ok out) :
    Registry.read cloned owner = .ok answer ∧ __Registry__read__invoke_raw_extern arg = .ok out ∧
    ∀ g, Extends f g → F_read.input_0.fromGuest g arg.reprWord.bv = .ok a ∧
      F_read.output_0.fromGuest g out.reprWord.bv = .ok x := by
  have body : Registry.read cloned owner = .ok answer := by
    rcases storage with ⟨map, get, lookupOk⟩ | ⟨get, rfl⟩
    · exact (read_present cloned owner s p map store persistent get).trans lookupOk
    · exact read_missing cloned owner s p store persistent get
  obtain ⟨wire, rep⟩ := output_facts env f out answer x output unwrapOut
  have dispatch := dispatch_read env cloned arg owner answer current copy convert unwrap body
  refine ⟨body, dispatch.trans wire, fun g growth => ?_⟩
  constructor
  · rw [← same, ValCodec.fromGuest, growth.admit input]
    exact F_read.input_0.roundtrip a
  · rw [ValCodec.fromGuest, growth.admit rep]
    exact F_read.output_0.roundtrip x

section Storage
open soroban_sdk.storage soroban_env_common.storage_type
variable {K V E F G : Type} (keyCodec : soroban_sdk.env.IntoVal K soroban_sdk.env.Env Val E)
    (valueCodec : soroban_env_common.convert.TryFromVal V soroban_sdk.env.Env Val F G)
    (s : Storage) (key : K) (ty : StorageType) (k : Val)

theorem persistent_clone (env : soroban_sdk.env.Env) (h : Calls.cloneEnv s.env = .ok env) :
    Storage.persistent s = .ok ⟨⟨env⟩⟩ := by
  simp only [Storage.persistent, Storage.Insts.CoreCloneClone.clone, h, bind_ok]

theorem get_absent (b : soroban_env_common.val.Bool)
    (hk : keyCodec.into_val key s.env = .ok k)
    (has : Calls.hasData s.env k ty = .ok (.Ok b)) (flag : Calls.asBool b = .ok false) :
    Storage.get keyCodec valueCodec s key ty = .ok none := by
  simp only [Storage.get, hk, Storage.has_internal, has, bind_ok,
    core.result.ResultTNever.Insts.Soroban_sdkUnwrapUnwrapInfallible.unwrap_infallible,
    core.convert.IntoFrom.into, flag, Bool.false_eq_true, ↓reduceIte]

theorem get_present (b : soroban_env_common.val.Bool) (raw : Val) (value : V)
    (hk : keyCodec.into_val key s.env = .ok k)
    (has : Calls.hasData s.env k ty = .ok (.Ok b)) (flag : Calls.asBool b = .ok true)
    (get : Calls.getData s.env k ty = .ok (.Ok raw))
    (parse : valueCodec.try_from_val s.env raw = .ok (.Ok value))
    (unwrap : Calls.unwrapResult valueCodec.corefmtDebugInst (.Ok value) = .ok value) :
    Storage.get keyCodec valueCodec s key ty = .ok (some value) := by
  simp only [Storage.get, hk, Storage.has_internal, has, bind_ok,
    core.result.ResultTNever.Insts.Soroban_sdkUnwrapUnwrapInfallible.unwrap_infallible,
    core.convert.IntoFrom.into, flag, ↓reduceIte,
    Storage.get_internal, get, parse, unwrap]

theorem get_has_failure (e : Aeneas.Std.Error)
    (hk : keyCodec.into_val key s.env = .ok k) (bad : Calls.hasData s.env k ty = .fail e) :
    Storage.get keyCodec valueCodec s key ty = .fail e := by
  simp only [Storage.get, hk, Storage.has_internal, bad, bind_ok, bind_fail]

theorem get_failure (b : soroban_env_common.val.Bool) (e : Aeneas.Std.Error)
    (hk : keyCodec.into_val key s.env = .ok k)
    (has : Calls.hasData s.env k ty = .ok (.Ok b)) (flag : Calls.asBool b = .ok true)
    (bad : Calls.getData s.env k ty = .fail e) :
    Storage.get keyCodec valueCodec s key ty = .fail e := by
  simp only [Storage.get, hk, Storage.has_internal, has, bind_ok, bind_fail,
    core.result.ResultTNever.Insts.Soroban_sdkUnwrapUnwrapInfallible.unwrap_infallible,
    core.convert.IntoFrom.into, flag, ↓reduceIte,
    Storage.get_internal, bad]

variable (writeCodec : soroban_sdk.env.IntoVal V soroban_sdk.env.Env Val F) (value : V) (w : Val)

theorem set_success (done : soroban_env_common.val.Void)
    (hk : keyCodec.into_val key s.env = .ok k)
    (hv : writeCodec.into_val value s.env = .ok w)
    (put : Calls.putData s.env k w ty = .ok (.Ok done)) :
    Storage.set keyCodec writeCodec s key value ty = .ok () := by
  simp only [Storage.set, hk, hv, put, bind_ok,
    core.result.ResultTNever.Insts.Soroban_sdkUnwrapUnwrapInfallible.unwrap_infallible]

theorem set_failure (e : Aeneas.Std.Error)
    (hk : keyCodec.into_val key s.env = .ok k)
    (hv : writeCodec.into_val value s.env = .ok w)
    (put : Calls.putData s.env k w ty = .fail e) :
    Storage.set keyCodec writeCodec s key value ty = .fail e := by
  simp only [Storage.set, hk, hv, put, bind_ok, bind_fail]
end Storage

section AccountsRead
open soroban_sdk.storage soroban_env_common.storage_type
local notation "accountsCodec" =>
  soroban_sdk.map.Map.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever
      intoAddr readAddress intoPos fromPos
local notation "persistentTy" => StorageType.Persistent

theorem load_absent (p : Persistent) (k : Val) (b : soroban_env_common.val.Bool)
    (hk : (intoKey).into_val DataKey.Accounts p.storage.env = .ok k)
    (has : Calls.hasData p.storage.env k persistentTy = .ok (.Ok b))
    (flag : Calls.asBool b = .ok false) :
    loadAccounts p = .ok none := by
  exact get_absent intoKey accountsCodec p.storage DataKey.Accounts persistentTy k b hk has flag

theorem accounts_decode (env : soroban_sdk.env.Env) (raw : Val) (map : Accounts)
    (object : Calls.mapObject dict env raw = .ok (.Ok map.obj))
    (copy : Calls.cloneEnv env = .ok map.env) :
    (accountsCodec).try_from_val env raw = .ok (.Ok map) := by
  simp only [soroban_sdk.map.Map.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever,
    soroban_sdk.map.Map.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever.try_from_val,
    soroban_sdk.map.Map.Insts.Soroban_env_commonConvertTryFromValEnvMapObjectNeverNever,
    soroban_sdk.map.Map.Insts.Soroban_env_commonConvertTryFromValEnvMapObjectNeverNever.try_from_val,
    soroban_env_common.convert.TryIntoVal.Blanket.try_into_val, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.ResultTNever.Insts.Soroban_sdkUnwrapUnwrapInfallible.unwrap_infallible,
    object, copy, bind_ok]

theorem load_present (p : Persistent) (k raw : Val) (b : soroban_env_common.val.Bool) (map : Accounts)
    (hk : (intoKey).into_val DataKey.Accounts p.storage.env = .ok k)
    (has : Calls.hasData p.storage.env k persistentTy = .ok (.Ok b))
    (flag : Calls.asBool b = .ok true)
    (get : Calls.getData p.storage.env k persistentTy = .ok (.Ok raw))
    (object : Calls.mapObject dict p.storage.env raw = .ok (.Ok map.obj))
    (copy : Calls.cloneEnv p.storage.env = .ok map.env)
    (unwrap : Calls.unwrapResult debugCE (.Ok map) = .ok map) :
    loadAccounts p = .ok (some map) := by
  exact get_present intoKey accountsCodec p.storage DataKey.Accounts persistentTy k b raw map
    hk has flag get (accounts_decode _ _ _ object copy) unwrap

theorem lookup_absent (map : Accounts) (owner : soroban_sdk.address.Address) (k : Val)
    (b : soroban_env_common.val.Bool)
    (hk : (intoAddr).into_val owner map.env = .ok k)
    (has : Calls.mapHas map.env map.obj k = .ok (.Ok b))
    (flag : Calls.asBool b = .ok false) :
    lookup map owner = Calls.unwrapResult debugCE (.Ok none) := by
  change soroban_sdk.env.IntoVal.Blanket.into_val dict (soroban_sdk.env.FromVal.Blanket dict address) owner map.env = .ok k at hk
  simp only [lookup, soroban_sdk.map.Map.get, soroban_sdk.map.Map.try_get, soroban_sdk.map.Map.impl.env,
    core.result.ResultTNever.Insts.Soroban_sdkUnwrapUnwrapInfallible.unwrap_infallible,
    core.convert.IntoFrom.into, hk, has, flag, bind_ok,
    Bool.false_eq_true, ↓reduceIte]

theorem lookup_present (map : Accounts) (owner : soroban_sdk.address.Address) (k raw : Val)
    (b : soroban_env_common.val.Bool) (v : Position)
    (hk : (intoAddr).into_val owner map.env = .ok k)
    (has : Calls.mapHas map.env map.obj k = .ok (.Ok b))
    (flag : Calls.asBool b = .ok true)
    (get : Calls.mapGetRaw map.env map.obj k = .ok (.Ok raw))
    (parse : decode map.env raw = .ok (.Ok v)) :
    lookup map owner = Calls.unwrapResult debugCE (.Ok (some v)) := by
  change soroban_sdk.env.IntoVal.Blanket.into_val dict (soroban_sdk.env.FromVal.Blanket dict address) owner map.env = .ok k at hk
  simp only [lookup, soroban_sdk.map.Map.get, soroban_sdk.map.Map.try_get, soroban_sdk.map.Map.impl.env,
    core.result.ResultTNever.Insts.Soroban_sdkUnwrapUnwrapInfallible.unwrap_infallible,
    core.convert.IntoFrom.into, hk, has, flag, get, bind_ok, ↓reduceIte,
    Position.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever, parse, core.result.Result.map,
    soroban_sdk.map.Map.try_get.closure.Insts.CoreOpsFunctionFnOnceTupleVOption.call_once, Bind.bind]

theorem lookup_raw_failure (map : Accounts) (owner : soroban_sdk.address.Address) (k : Val)
    (b : soroban_env_common.val.Bool) (e : Aeneas.Std.Error)
    (hk : (intoAddr).into_val owner map.env = .ok k)
    (has : Calls.mapHas map.env map.obj k = .ok (.Ok b))
    (flag : Calls.asBool b = .ok true)
    (get : Calls.mapGetRaw map.env map.obj k = .fail e) :
    lookup map owner = .fail e := by
  change soroban_sdk.env.IntoVal.Blanket.into_val dict (soroban_sdk.env.FromVal.Blanket dict address) owner map.env = .ok k at hk
  simp only [lookup, soroban_sdk.map.Map.get, soroban_sdk.map.Map.try_get, soroban_sdk.map.Map.impl.env,
    core.result.ResultTNever.Insts.Soroban_sdkUnwrapUnwrapInfallible.unwrap_infallible,
    core.convert.IntoFrom.into, hk, has, flag, get, bind_ok, bind_fail, ↓reduceIte]

theorem lookup_invalid (map : Accounts) (owner : soroban_sdk.address.Address) (k raw : Val)
    (b : soroban_env_common.val.Bool)
    (hk : (intoAddr).into_val owner map.env = .ok k)
    (has : Calls.mapHas map.env map.obj k = .ok (.Ok b))
    (flag : Calls.asBool b = .ok true)
    (get : Calls.mapGetRaw map.env map.obj k = .ok (.Ok raw))
    (parse : decode map.env raw = .ok (.Err ())) :
    lookup map owner = Calls.unwrapResult debugCE (.Err () : core.result.Result (Option Position) ConversionError) := by
  change soroban_sdk.env.IntoVal.Blanket.into_val dict (soroban_sdk.env.FromVal.Blanket dict address) owner map.env = .ok k at hk
  simp only [lookup, soroban_sdk.map.Map.get, soroban_sdk.map.Map.try_get, soroban_sdk.map.Map.impl.env,
    core.result.ResultTNever.Insts.Soroban_sdkUnwrapUnwrapInfallible.unwrap_infallible,
    core.convert.IntoFrom.into, hk, has, flag, get, bind_ok, ↓reduceIte,
    Position.Insts.Soroban_env_commonConvertTryFromValEnvValConversionErrorNever, parse, core.result.Result.map]

/-- A missing key and a conversion failure have distinct callback results. -/
def MapReadFacts (owner : soroban_sdk.address.Address) (map : Accounts) (answer : Option Position) : Prop :=
  ∃ (k : Val) (b : soroban_env_common.val.Bool),
    (intoAddr).into_val owner map.env = .ok k ∧
    Calls.mapHas map.env map.obj k = .ok (.Ok b) ∧
    Calls.unwrapResult debugCE (.Ok answer) = .ok answer ∧
    match answer with
    | none => Calls.asBool b = .ok false
    | some v => Calls.asBool b = .ok true ∧ ∃ raw,
        Calls.mapGetRaw map.env map.obj k = .ok (.Ok raw) ∧ decode map.env raw = .ok (.Ok v)

theorem lookup_from_host (owner : soroban_sdk.address.Address) (map : Accounts) (answer : Option Position)
    (facts : MapReadFacts owner map answer) : lookup map owner = .ok answer := by
  obtain ⟨k, b, hk, has, unwrap, branch⟩ := facts
  cases answer with
  | none => exact (lookup_absent map owner k b hk has branch).trans unwrap
  | some v =>
    obtain ⟨flag, raw, get, parse⟩ := branch
    exact (lookup_present map owner k raw b v hk has flag get parse).trans unwrap

def LedgerReadFacts (owner : soroban_sdk.address.Address) (p : Persistent) (answer : Option Position) : Prop :=
  ∃ (k : Val) (b : soroban_env_common.val.Bool),
    keyEncode p.storage.env .Accounts = .ok (.Ok k) ∧
    Calls.unwrapResult debugCE (.Ok k) = .ok k ∧
    Calls.hasData p.storage.env k persistentTy = .ok (.Ok b) ∧
    ((Calls.asBool b = .ok false ∧ answer = none) ∨
     (Calls.asBool b = .ok true ∧ ∃ (raw : Val) (map : Accounts),
       Calls.getData p.storage.env k persistentTy = .ok (.Ok raw) ∧
       Calls.mapObject dict p.storage.env raw = .ok (.Ok map.obj) ∧
       Calls.cloneEnv p.storage.env = .ok map.env ∧
       Calls.unwrapResult debugCE (.Ok map) = .ok map ∧ MapReadFacts owner map answer))

theorem storage_from_host (owner : soroban_sdk.address.Address) (p : Persistent) (answer : Option Position)
    (facts : LedgerReadFacts owner p answer) : ReadStorage owner p answer := by
  obtain ⟨k, b, enc, unwrapKey, has, branch⟩ := facts
  have hk : (intoKey).into_val DataKey.Accounts p.storage.env = .ok k := by
    change (do
      let r ← keyEncode p.storage.env .Accounts
      Calls.unwrapResult debugCE r) = .ok k
    rw [enc]
    simp only [Bind.bind, bind_ok, unwrapKey]
  rcases branch with ⟨flag, absent⟩ | ⟨flag, raw, map, get, object, copy, unwrap, lookupFacts⟩
  · exact .inr ⟨load_absent p k b hk has flag, absent⟩
  · exact .inl ⟨map, load_present p k raw b map hk has flag get object copy unwrap,
      lookup_from_host owner map answer lookupFacts⟩

theorem read_abi_from_host (env cloned : soroban_sdk.env.Env) (arg out : Val)
    (owner : soroban_sdk.address.Address) (a : StellarAsset.Address)
    (s : Storage) (p : Persistent) (answer : Option Position) (x : Option T_Position) (f : Frame)
    (current : Calls.currentEnv = .ok env) (copy : Calls.cloneEnv env = .ok cloned)
    (convert : parseArgument dict readAddress env arg = .ok (.Ok owner))
    (unwrap : Calls.unwrapResult debugCE (.Ok owner) = .ok owner)
    (same : owner.reprWord.bv = arg.reprWord.bv) (input : admit f owner.reprWord.bv = .ok a.value)
    (store : Calls.storage cloned = .ok s) (clone : Calls.cloneEnv s.env = .ok p.storage.env)
    (ledger : LedgerReadFacts owner p answer) (output : OutputFacts env f out answer x)
    (unwrapOut : Calls.unwrapResult debugCE (.Ok out) = .ok out) :
    Registry.read cloned owner = .ok answer ∧ __Registry__read__invoke_raw_extern arg = .ok out ∧
    ∀ g, Extends f g → F_read.input_0.fromGuest g arg.reprWord.bv = .ok a ∧
      F_read.output_0.fromGuest g out.reprWord.bv = .ok x :=
  read_abi env cloned arg out owner a s p answer x f current copy convert unwrap same input store
    (persistent_clone s p.storage.env clone) (storage_from_host owner p answer ledger) output unwrapOut

end AccountsRead

section Initialization
open soroban_sdk.storage soroban_env_common.storage_type
local notation "intoMap" => soroban_sdk.env.IntoVal.Blanket dict (soroban_sdk.env.FromVal.Blanket dict
    (Val.Insts.Soroban_env_commonConvertTryFromValEnvMapNeverNever intoAddr readAddress intoPos fromPos))
local notation "intoSupply" => soroban_sdk.env.IntoVal.Blanket dict (soroban_sdk.env.FromVal.Blanket dict
    (Val.Insts.Soroban_env_commonConvertTryFromValEI128ErrorClause0_Clause0_Error dict))
local notation "newAccounts" => soroban_sdk.map.Map.new intoAddr readAddress intoPos fromPos

variable (env env' : soroban_sdk.env.Env) (obj : MapObject)
theorem new_accounts (clone : Calls.cloneEnv env = .ok env')
    (fresh : Calls.external169 env = .ok (.Ok obj)) :
    newAccounts env = .ok ⟨env', obj, (), ()⟩ := by
  simp only [soroban_sdk.map.Map.new, clone, fresh, bind_ok,
    core.result.ResultTNever.Insts.Soroban_sdkUnwrapUnwrapInfallible.unwrap_infallible,
    soroban_sdk.map.Map.unchecked_new]

variable (s : Storage) (p : Persistent) (map : Accounts)
    (created : newAccounts env = .ok map)
    (store : Calls.storage env = .ok s)
    (persistent : Storage.persistent s = .ok p)

include created store persistent in
theorem initialize_writes :
    Registry.initialize env = (do
      Storage.set intoKey intoMap p.storage DataKey.Accounts map StorageType.Persistent
      Storage.set intoKey intoSupply p.storage DataKey.TotalSupply 0#i128 StorageType.Persistent) := by
  simp only [Registry.initialize, created, store, persistent, bind_ok, Persistent.set]

variable (ka wa kt wt : Val) (done : Void)
    (ha : (intoKey).into_val DataKey.Accounts p.storage.env = .ok ka)
    (ma : (intoMap).into_val map p.storage.env = .ok wa)
    (pa : Calls.putData p.storage.env ka wa StorageType.Persistent = .ok (.Ok done))
    (ht : (intoKey).into_val DataKey.TotalSupply p.storage.env = .ok kt)
    (mt : (intoSupply).into_val 0#i128 p.storage.env = .ok wt)

include created store persistent ha ma in
theorem initialize_accounts_failure (e : Aeneas.Std.Error)
    (fail : Calls.putData p.storage.env ka wa StorageType.Persistent = .fail e) :
    Registry.initialize env = .fail e := by
  rw [initialize_writes env s p map created store persistent,
      set_failure intoKey p.storage DataKey.Accounts StorageType.Persistent ka intoMap map wa e ha ma fail]
  simp only [bind_ok, bind_fail]

include created store persistent ha ma pa ht mt in
theorem initialize_supply_failure (e : Aeneas.Std.Error)
    (fail : Calls.putData p.storage.env kt wt StorageType.Persistent = .fail e) :
    Registry.initialize env = .fail e := by
  rw [initialize_writes env s p map created store persistent,
      set_success intoKey p.storage DataKey.Accounts StorageType.Persistent ka intoMap map wa done ha ma pa,
      set_failure intoKey p.storage DataKey.TotalSupply StorageType.Persistent kt intoSupply 0#i128 wt e ht mt fail]
  simp only [bind_ok, bind_fail]

include created store persistent ha ma pa ht mt in
theorem initialize_success (done' : Void)
    (pt : Calls.putData p.storage.env kt wt StorageType.Persistent = .ok (.Ok done')) :
    Registry.initialize env = .ok () := by
  rw [initialize_writes env s p map created store persistent,
      set_success intoKey p.storage DataKey.Accounts StorageType.Persistent ka intoMap map wa done ha ma pa,
      set_success intoKey p.storage DataKey.TotalSupply StorageType.Persistent kt intoSupply 0#i128 wt done' ht mt pt]
  simp only [bind_ok, bind_fail]
end Initialization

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
#audit_local_soroban_theorem RecordProof.decode_refines
#emit_soroban_theorem_type RecordProof.decode_refines
#audit_local_soroban_theorem RecordProof.decode_map_error
#emit_soroban_theorem_type RecordProof.decode_map_error
#audit_local_soroban_theorem RecordProof.decode_unpack_failure
#emit_soroban_theorem_type RecordProof.decode_unpack_failure
#audit_local_soroban_theorem RecordProof.key_encode_fields
#emit_soroban_theorem_type RecordProof.key_encode_fields
#audit_local_soroban_theorem RecordProof.key_symbol_error
#emit_soroban_theorem_type RecordProof.key_symbol_error
#audit_local_soroban_theorem RecordProof.key_encode_refines
#emit_soroban_theorem_type RecordProof.key_encode_refines
#audit_local_soroban_theorem RecordProof.distinct_key_words
#emit_soroban_theorem_type RecordProof.distinct_key_words
#audit_local_soroban_theorem RecordProof.read_present
#emit_soroban_theorem_type RecordProof.read_present
#audit_local_soroban_theorem RecordProof.read_missing
#emit_soroban_theorem_type RecordProof.read_missing
#audit_local_soroban_theorem RecordProof.read_storage_failure
#emit_soroban_theorem_type RecordProof.read_storage_failure
#audit_local_soroban_theorem RecordProof.dispatch_read
#emit_soroban_theorem_type RecordProof.dispatch_read
#audit_local_soroban_theorem RecordProof.dispatch_read_failure
#emit_soroban_theorem_type RecordProof.dispatch_read_failure
#audit_local_soroban_theorem RecordProof.publish_some
#emit_soroban_theorem_type RecordProof.publish_some
#audit_local_soroban_theorem RecordProof.publish_none
#emit_soroban_theorem_type RecordProof.publish_none
#audit_local_soroban_theorem RecordProof.publish_some_failure
#emit_soroban_theorem_type RecordProof.publish_some_failure
#audit_local_soroban_theorem RecordProof.publish_some_error
#emit_soroban_theorem_type RecordProof.publish_some_error
#audit_local_soroban_theorem RecordProof.output_facts
#emit_soroban_theorem_type RecordProof.output_facts
#audit_local_soroban_theorem RecordProof.read_abi
#emit_soroban_theorem_type RecordProof.read_abi
#audit_local_soroban_theorem RecordProof.persistent_clone
#emit_soroban_theorem_type RecordProof.persistent_clone
#audit_local_soroban_theorem RecordProof.get_absent
#emit_soroban_theorem_type RecordProof.get_absent
#audit_local_soroban_theorem RecordProof.get_present
#emit_soroban_theorem_type RecordProof.get_present
#audit_local_soroban_theorem RecordProof.get_has_failure
#emit_soroban_theorem_type RecordProof.get_has_failure
#audit_local_soroban_theorem RecordProof.get_failure
#emit_soroban_theorem_type RecordProof.get_failure
#audit_local_soroban_theorem RecordProof.set_success
#emit_soroban_theorem_type RecordProof.set_success
#audit_local_soroban_theorem RecordProof.set_failure
#emit_soroban_theorem_type RecordProof.set_failure
#audit_local_soroban_theorem RecordProof.load_absent
#emit_soroban_theorem_type RecordProof.load_absent
#audit_local_soroban_theorem RecordProof.accounts_decode
#emit_soroban_theorem_type RecordProof.accounts_decode
#audit_local_soroban_theorem RecordProof.load_present
#emit_soroban_theorem_type RecordProof.load_present
#audit_local_soroban_theorem RecordProof.lookup_absent
#emit_soroban_theorem_type RecordProof.lookup_absent
#audit_local_soroban_theorem RecordProof.lookup_present
#emit_soroban_theorem_type RecordProof.lookup_present
#audit_local_soroban_theorem RecordProof.lookup_raw_failure
#emit_soroban_theorem_type RecordProof.lookup_raw_failure
#audit_local_soroban_theorem RecordProof.lookup_invalid
#emit_soroban_theorem_type RecordProof.lookup_invalid
#audit_local_soroban_theorem RecordProof.lookup_from_host
#emit_soroban_theorem_type RecordProof.lookup_from_host
#audit_local_soroban_theorem RecordProof.storage_from_host
#emit_soroban_theorem_type RecordProof.storage_from_host
#audit_local_soroban_theorem RecordProof.read_abi_from_host
#emit_soroban_theorem_type RecordProof.read_abi_from_host
#audit_local_soroban_theorem RecordProof.new_accounts
#emit_soroban_theorem_type RecordProof.new_accounts
#audit_local_soroban_theorem RecordProof.initialize_writes
#emit_soroban_theorem_type RecordProof.initialize_writes
#audit_local_soroban_theorem RecordProof.initialize_accounts_failure
#emit_soroban_theorem_type RecordProof.initialize_accounts_failure
#audit_local_soroban_theorem RecordProof.initialize_supply_failure
#emit_soroban_theorem_type RecordProof.initialize_supply_failure
#audit_local_soroban_theorem RecordProof.initialize_success
#emit_soroban_theorem_type RecordProof.initialize_success
#assert_module_standard_axioms
