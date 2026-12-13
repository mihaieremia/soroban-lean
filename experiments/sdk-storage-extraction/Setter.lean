import Storage.Funs
import SorobanLean.ProofAudit

namespace SdkSetter
open Aeneas Aeneas.Std strict_registry
open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.TypedStorage SorobanLean.SDK.StorageCodecs

abbrev Env := soroban_sdk.env.Env
abbrev Into (K ε : Type) := soroban_sdk.env.IntoVal K Env RuntimeVal ε
abbrev Kind := soroban_env_common.storage_type.StorageType
abbrev Store := soroban_sdk.storage.Storage


variable {K V E F : Type} (key : Into K E) (value : Into V F)

theorem dispatch (st : Store) (k : K) (v : V) (d : Kind) :
    soroban_sdk.storage.Storage.set key value st k v d =
    (do let a ← key.into_val k st.env
        let b ← value.into_val v st.env
        st.env a b (storageClass d)) := by
  unfold soroban_sdk.storage.Storage.set
  congr 1
  funext a
  congr 1
  funext b
  unfold soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever.put_contract_data
  simp only [Aeneas.Std.bind_assoc, bind_ok, core.result.ResultTNever.Insts.Soroban_sdkUnwrapUnwrapInfallible.unwrap_infallible]
  exact Aeneas.Std.bind_pure _

def applySetter (d : Storage.Durability) (env : Env) (k : K) (v : V) : Result Unit :=
  match d with
  | .persistent => persistent_set key value ⟨⟨env⟩⟩ k v
  | .temporary => temporary_set key value ⟨⟨env⟩⟩ k v
  | .instance => instance_set key value ⟨⟨env⟩⟩ k v

theorem dispatch_all (d : Storage.Durability) (env : Env) (k : K) (v : V) :
    applySetter key value d env k v =
    (do let a ← key.into_val k env
        let b ← value.into_val v env
        env a b d) := by
  cases d
  · exact dispatch key value ⟨env⟩ k v .Temporary
  · exact dispatch key value ⟨env⟩ k v .Persistent
  · exact dispatch key value ⟨env⟩ k v .Instance

theorem key_error (d : Storage.Durability) (env : Env) (k : K) (v : V) (err : Aeneas.Std.Error)
    (failed : key.into_val k env = .fail err) :
    applySetter key value d env k v = .fail err := by
  rw [dispatch_all, failed, bind_fail]

theorem value_error (d : Storage.Durability) (env : Env) (k : K) (v : V) (raw : RuntimeVal)
    (err : Aeneas.Std.Error) (first : key.into_val k env = .ok raw)
    (failed : value.into_val v env = .fail err) :
    applySetter key value d env k v = .fail err := by
  rw [dispatch_all, first, bind_ok, failed, bind_fail]

theorem exact_call (d : Storage.Durability) (env : Env) (k : K) (v : V) (a b : RuntimeVal)
    (hk : key.into_val k env = .ok a) (hv : value.into_val v env = .ok b) :
    applySetter key value d env k v = env a b d := by
  rw [dispatch_all, hk, bind_ok, hv, bind_ok]

/-- Every observation sees the entire modeled transaction outcome. Aeneas erases
shared-reference mutations, so observing the one SDK boundary call is explicit. -/
abbrev Observer := (Except HostError Unit × State) → Result Unit

def ledger (ctx : Context) (s : State) (observe : Observer) : Env :=
  fun a b d => observe (runTx (Cell.change fun st => putContractData ctx st d a b) s)

theorem observe_set (c : Cell K V) (v : V) (s : State) (observe : Observer)
    (hk : key.into_val c.key (ledger c.ctx s observe) = .ok (c.kc.encode c.key))
    (hv : value.into_val v (ledger c.ctx s observe) = .ok (c.vc.encode v)) :
    applySetter key value c.d (ledger c.ctx s observe) c.key v =
      observe (runTx (c.set v) s) :=
  exact_call key value c.d _ c.key v _ _ hk hv

/- The SDK trait contains an environment superclass. Its other methods are
unused in these extracted bodies. Exhibit a total inhabitant independently. -/
set_option maxHeartbeats 3000000 in
def witness : soroban_env_common.env.Env Env Unit := by
  constructor
  all_goals repeat' first | exact Result.fail .panic | (intro) | constructor

def usingCodec (encode : K → RuntimeVal) : Into K Unit :=
  ⟨witness, fun k _ => .ok (encode k)⟩

theorem codec_set (c : Cell K V) (v : V) (s : State) (observe : Observer) :
    applySetter (usingCodec c.kc.encode) (usingCodec c.vc.encode)
      c.d (ledger c.ctx s observe) c.key v = observe (runTx (c.set v) s) :=
  observe_set _ _ c v s observe rfl rfl

def Observed (c : Cell K V) (v : V) (s : State) (out : Except HostError Unit × State) : Prop :=
  ∀ observe : Observer, applySetter (usingCodec c.kc.encode) (usingCodec c.vc.encode)
    c.d (ledger c.ctx s observe) c.key v = observe out

theorem exact_observation (c : Cell K V) (v : V) (s : State)
    (out : Except HostError Unit × State) :
    Observed c v s out ↔ runTx (c.set v) s = out := by
  classical
  constructor
  · intro h
    let probe : Observer := fun x => if x = out then .ok () else .fail .panic
    have same := (codec_set c v s probe).symm.trans (h probe)
    by_contra ne
    simp [probe, ne] at same
  · rintro rfl
    exact codec_set c v s

theorem success (c : Cell K V) (v : V) (s t : State)
    (ok : Observed c v s (.ok (), t)) :
    c.read t = .ok (some v) ∧
    ∀ {K' V' : Type} (other : Cell K' V'), other.slot ≠ c.slot → other.read t = other.read s := by
  have ran := (exact_observation c v s _).mp ok
  have saved : (c.set v).run s = (.ok (), t) := by
    unfold runTx at ran
    split at ran
    · cases ran; assumption
    · cases ran
  exact ⟨c.set_readback saved, fun other ne => c.set_frame other ne saved⟩

theorem rollback (c : Cell K V) (v : V) (s t : State) (err : HostError)
    (bad : Observed c v s (.error err, t)) :
    t.store = s.store ∧ t.contractTtl = s.contractTtl :=
  failed_storage ((exact_observation c v s _).mp bad)

end SdkSetter
#audit_local_soroban_theorem SdkSetter.dispatch
#emit_soroban_theorem_type SdkSetter.dispatch
#audit_local_soroban_theorem SdkSetter.dispatch_all
#emit_soroban_theorem_type SdkSetter.dispatch_all
#audit_local_soroban_theorem SdkSetter.key_error
#emit_soroban_theorem_type SdkSetter.key_error
#audit_local_soroban_theorem SdkSetter.value_error
#emit_soroban_theorem_type SdkSetter.value_error
#audit_local_soroban_theorem SdkSetter.exact_call
#emit_soroban_theorem_type SdkSetter.exact_call
#audit_local_soroban_theorem SdkSetter.observe_set
#emit_soroban_theorem_type SdkSetter.observe_set
#audit_local_soroban_theorem SdkSetter.codec_set
#emit_soroban_theorem_type SdkSetter.codec_set
#audit_local_soroban_theorem SdkSetter.exact_observation
#emit_soroban_theorem_type SdkSetter.exact_observation
#audit_local_soroban_theorem SdkSetter.success
#emit_soroban_theorem_type SdkSetter.success
#audit_local_soroban_theorem SdkSetter.rollback
#emit_soroban_theorem_type SdkSetter.rollback
#assert_module_standard_axioms
