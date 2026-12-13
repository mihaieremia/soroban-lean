import GuestMap.Funs

open Aeneas Aeneas.Std map_extraction
open SorobanLean.Host SorobanLean.SDK
open soroban_sdk.env.Env.Insts.Soroban_env_commonEnvEnvNever

namespace MapRefinement
set_option maxHeartbeats 1500000

variable {K V E₁ E₂ E₃ E₄ D F : Type}
  (ki : soroban_sdk.env.IntoVal K MapBoundary RuntimeVal E₁)
  (kd : soroban_env_common.convert.TryFromVal K MapBoundary RuntimeVal D E₂)
  (vi : soroban_sdk.env.IntoVal V MapBoundary RuntimeVal E₃)
  (vd : soroban_env_common.convert.TryFromVal V MapBoundary RuntimeVal F E₄)
  (m : soroban_sdk.map.Map K V) (k : K) (v : V)

/-- The extracted mutable update installs the host-returned snapshot only
after successful key conversion, value conversion and map_put, in order. -/
theorem set_exact :
    soroban_sdk.map.Map.set ki kd vi vd m k v = (do
      let key ← ki.into_val k m.env
      let val ← vi.into_val v m.env
      let obj ← m.env.put m.obj key val
      .ok {m with obj := obj}) := by
  simp only [soroban_sdk.map.Map.set, soroban_sdk.map.Map.impl.env, map_put,
    core.result.ResultTNever.Insts.Soroban_sdkUnwrapUnwrapInfallible.unwrap_infallible,
    Aeneas.Std.bind_assoc, bind_ok]

/-- No lookup or conversion is performed on the absent branch. Ordinary
decoder rejection remains an inner error, distinct from a failed host call. -/
theorem try_get_exact :
    soroban_sdk.map.Map.try_get ki kd vi vd m k = (do
      let key ← ki.into_val k m.env
      let present ← m.env.has m.obj key
      if present then
        let val ← m.env.get m.obj key
        let decoded ← vd.try_from_val m.env val
        match decoded with
        | .Ok x => .ok (.Ok (some x))
        | .Err e => .ok (.Err e)
      else .ok (.Ok none)) := by
  simp only [soroban_sdk.map.Map.try_get, soroban_sdk.map.Map.impl.env, map_has, map_get,
    core.result.ResultTNever.Insts.Soroban_sdkUnwrapUnwrapInfallible.unwrap_infallible,
    core.convert.IntoFrom.into,
    Bool.Insts.CoreConvertFromBool.from, Aeneas.Std.bind_assoc, bind_ok]
  congr 1
  funext key
  congr 1
  funext found
  cases found with
  | false => rfl
  | true =>
    simp only [↓reduceIte]
    congr 1
    funext value
    congr 1
    funext decoded
    cases decoded <;> simp [core.result.Result.map,
      soroban_sdk.map.Map.try_get.closure.Insts.CoreOpsFunctionFnOnceTupleVOption.call_once]

/-- Native SDK unwrap turns an ordinary decoder error into panic. -/
theorem get_exact :
    soroban_sdk.map.Map.get ki kd vi vd m k = (do
      let attempt ← soroban_sdk.map.Map.try_get ki kd vi vd m k
      match attempt with
      | .Ok x => .ok x
      | .Err _ => .fail .panic) := by
  unfold soroban_sdk.map.Map.get
  congr 1
  funext val
  cases val <;> rfl

theorem set_key_failure (e : Aeneas.Std.Error) (hk : ki.into_val k m.env = .fail e) :
    write ki kd vi vd m k v = .fail e := by
  rw [write, set_exact, hk, bind_fail]

theorem set_value_failure (key : RuntimeVal) (e : Aeneas.Std.Error)
    (hk : ki.into_val k m.env = .ok key) (hv : vi.into_val v m.env = .fail e) :
    write ki kd vi vd m k v = .fail e := by
  rw [write, set_exact, hk, bind_ok, hv, bind_fail]

theorem put_failure (key val : RuntimeVal) (e : Aeneas.Std.Error)
    (hk : ki.into_val k m.env = .ok key) (hv : vi.into_val v m.env = .ok val)
    (h : m.env.put m.obj key val = .fail e) :
    write ki kd vi vd m k v = .fail e := by
  rw [write, set_exact, hk, bind_ok, hv, bind_ok, h, bind_fail]

theorem absent (key : RuntimeVal) (hk : ki.into_val k m.env = .ok key)
    (missing : m.env.has m.obj key = .ok false) :
    checked ki kd vi vd m k = .ok (.Ok none) ∧ read ki kd vi vd m k = .ok none := by
  rw [checked, map_extraction.read, get_exact, try_get_exact, hk, bind_ok, missing, bind_ok]
  simp [bind_ok]

theorem has_failure (key : RuntimeVal) (e : Aeneas.Std.Error)
    (hk : ki.into_val k m.env = .ok key) (h : m.env.has m.obj key = .fail e) :
    checked ki kd vi vd m k = .fail e ∧ read ki kd vi vd m k = .fail e := by
  rw [checked, map_extraction.read, get_exact, try_get_exact, hk, bind_ok, h, bind_fail, bind_fail]
  exact ⟨rfl,rfl⟩

theorem get_failure (key : RuntimeVal) (e : Aeneas.Std.Error)
    (hk : ki.into_val k m.env = .ok key) (has : m.env.has m.obj key = .ok true)
    (h : m.env.get m.obj key = .fail e) :
    checked ki kd vi vd m k = .fail e ∧ read ki kd vi vd m k = .fail e := by
  rw [checked, map_extraction.read, get_exact, try_get_exact, hk, bind_ok, has, bind_ok, ite_eq_left rfl,
    h, bind_fail, bind_fail]
  exact ⟨rfl,rfl⟩

theorem conversion_failure (key val : RuntimeVal) (e : F)
    (hk : ki.into_val k m.env = .ok key) (has : m.env.has m.obj key = .ok true)
    (got : m.env.get m.obj key = .ok val) (bad : vd.try_from_val m.env val = .ok (.Err e)) :
    checked ki kd vi vd m k = .ok (.Err e) ∧ read ki kd vi vd m k = .fail .panic := by
  rw [checked, map_extraction.read, get_exact, try_get_exact, hk, bind_ok, has, bind_ok, ite_eq_left rfl,
    got, bind_ok, bad, bind_ok]
  simp [bind_ok]

/- Concrete dictionary witnesses discharge the superclass inhabitance
requirement. Unrelated methods are unused by these SDK functions. -/
set_option maxHeartbeats 3000000 in
def witness : soroban_env_common.env.Env MapBoundary Unit := by
  constructor
  all_goals repeat' first | exact Result.fail .panic | (intro) | constructor

open StorageCodecs
def intoDict (c : ValCodec K) : soroban_sdk.env.IntoVal K MapBoundary RuntimeVal Unit :=
  ⟨witness, fun x _ => .ok (c.encode x)⟩

def toRust {α ε : Type} : Except ε α → core.result.Result α ε
  | .ok x => .Ok x
  | .error e => .Err e

def fromDict (c : ValCodec K) :
    soroban_env_common.convert.TryFromVal K MapBoundary RuntimeVal HostError Unit where
  envEnvInst := witness
  corefmtDebugInst := ⟨fun _ _ => .fail .panic⟩
  coreconvertIntoSelf_ErrorErrorInst := ⟨fun _ => .fail .panic⟩
  try_from_val _ val := .ok (toRust (c.decode val))

/-- The SDK does not expose a recoverable error on these host calls. The
boundary translates a host error into the supplied outer failure. -/
def project (err : CollectionAbi.MapError → Aeneas.Std.Error) {α : Type} :
    Except CollectionAbi.MapError α → Result α
  | .ok x => .ok x
  | .error e => .fail (err e)

def model (err : CollectionAbi.MapError → Aeneas.Std.Error) : MapBoundary where
  put m k v := project err (CollectionAbi.mapPut m k v)
  has m k := project err (CollectionAbi.mapHas m k)
  get m k := project err (CollectionAbi.mapGet m k)

variable (err : CollectionAbi.MapError → Aeneas.Std.Error)
  (kc : ValCodec K) (vc : ValCodec V) (entries : CollectionAbi.Entries)

def wrap : soroban_sdk.map.Map K V := ⟨model err, entries, (), ()⟩

def outcome (err : CollectionAbi.MapError → Aeneas.Std.Error) {α : Type} :
    Map.Result Empty α → Result α
  | .ok x => .ok x
  | .error (.host e) => .fail (err e)
  | .error .conversionPanic => .fail .panic

theorem set_model :
    write (intoDict kc) (fromDict kc) (intoDict vc) (fromDict vc) (wrap err entries) k v =
      (do let obj ← outcome err (Map.set StoredMap.cmp entries (kc.encode k) (vc.encode v))
          .ok (wrap err obj)) := by
  rw [write, set_exact]
  simp only [intoDict, wrap, model, bind_ok]
  change Aeneas.Std.bind (project err (MapModel.put StoredMap.cmp entries (kc.encode k) (vc.encode v))) _ =
    Aeneas.Std.bind (outcome err (Except.mapError Map.Error.host
      (MapModel.put StoredMap.cmp entries (kc.encode k) (vc.encode v)))) _
  cases MapModel.put StoredMap.cmp entries (kc.encode k) (vc.encode v) <;> rfl

theorem try_get_model :
    checked (intoDict kc) (fromDict kc) (intoDict vc) (fromDict vc) (wrap err entries) k =
      (do let item ← outcome err (Map.try_get StoredMap.cmp vc.decode entries (kc.encode k))
          .ok (toRust item)) := by
  rw [checked, try_get_exact]
  simp only [intoDict, fromDict, wrap, model, bind_ok]
  unfold CollectionAbi.mapHas CollectionAbi.mapGet Map.try_get Map.contains_key Map.try_get_unchecked
  change _ = Aeneas.Std.bind (outcome err (Except.bind
    (Except.mapError Map.Error.host (MapModel.has StoredMap.cmp entries (kc.encode k)))
    (fun present => if present then
      (Except.map (Except.map some) (Except.map vc.decode
        (Except.mapError Map.Error.host (MapModel.get StoredMap.cmp entries (kc.encode k)))))
    else .ok (.ok none)))) _
  unfold StoredMap.cmp
  cases h : MapModel.has (CollectionAbi.cmp (ε := Empty)) entries (kc.encode k) with
  | error e => simp [Except.mapError, Except.bind, outcome, project, bind_fail]
  | ok present =>
    cases present with
    | false => simp [Except.mapError, Except.bind, outcome, project, bind_ok, toRust]
    | true =>
      cases got : MapModel.get (CollectionAbi.cmp (ε := Empty)) entries (kc.encode k) with
      | error e => simp [Except.mapError, Except.bind, Except.map, outcome, project, bind_fail, bind_ok]
      | ok raw =>
        cases h : vc.decode raw <;>
          simp [Except.mapError, Except.bind, Except.map, outcome, project, bind_ok, toRust, h]

theorem get_model :
    map_extraction.read (intoDict kc) (fromDict kc) (intoDict vc) (fromDict vc)
      (wrap err entries) k =
      outcome err (Map.get StoredMap.cmp vc.decode entries (kc.encode k)) := by
  have check := try_get_model k err kc vc entries
  unfold checked at check
  rw [map_extraction.read, get_exact, check, Map.get]
  cases Map.try_get StoredMap.cmp vc.decode entries (kc.encode k) with
  | error e =>
    cases e <;> simp [Except.bind, Bind.bind, outcome, bind_fail]
  | ok val =>
    cases val <;> simp [Except.bind, Bind.bind, outcome, bind_ok, toRust, Vector.unwrapConversion]

theorem written_iff (next : CollectionAbi.Entries) :
    write (intoDict kc) (fromDict kc) (intoDict vc) (fromDict vc) (wrap err entries) k v =
      .ok (wrap err next) ↔
    Map.set StoredMap.cmp entries (kc.encode k) (vc.encode v) = .ok next := by
  rw [set_model]
  cases Map.set StoredMap.cmp entries (kc.encode k) (vc.encode v) with
  | error e => cases e <;> simp [outcome, bind_fail]
  | ok m => simp [outcome, bind_ok, wrap]

/-- Every admitted initial map with spare capacity permits the extracted
update and typed readback. The other-key law allows failed initial reads. -/
theorem roundtrip (ordered : CollectionAbi.Ordered entries) (room : entries.length + 1 < 2^32) :
    ∃ next, write (intoDict kc) (fromDict kc) (intoDict vc) (fromDict vc)
        (wrap err entries) k v = .ok (wrap err next) ∧
      map_extraction.read (intoDict kc) (fromDict kc) (intoDict vc) (fromDict vc)
        (wrap err next) k = .ok (some v) ∧
      ∀ q, q ≠ k →
        map_extraction.read (intoDict kc) (fromDict kc) (intoDict vc) (fromDict vc)
          (wrap err next) q =
        map_extraction.read (intoDict kc) (fromDict kc) (intoDict vc) (fromDict vc)
          (wrap err entries) q := by
  obtain ⟨next, set, _⟩ := StoredMap.write_available ⟨kc.toKeyCodec, vc⟩ ordered room k (some v)
  change Map.set StoredMap.cmp entries (kc.encode k) (vc.encode v) = .ok next at set
  refine ⟨next, (written_iff k v err kc vc entries next).mpr set, ?_, ?_⟩
  · rw [get_model, Map.get_after_set_same Map.runtimeComparisonLaws set (vc.roundtrip v)]
    rfl
  · intro q distinct
    rw [get_model, get_model, Map.get_after_set_other Map.runtimeComparisonLaws ordered set
        (fun same => distinct (kc.injective same))]

theorem aggregate (amount : RuntimeVal → Int) (next : CollectionAbi.Entries)
    (written : write (intoDict kc) (fromDict kc) (intoDict vc) (fromDict vc)
      (wrap err entries) k v = .ok (wrap err next)) :
    ∃ old, Map.get StoredMap.cmp (Except.ok (ε := Unit)) entries (kc.encode k) = .ok old ∧
    Map.sumBy amount next =
      Map.sumBy amount entries + (amount (vc.encode v) - (old.map amount).getD 0) :=
  Map.sumBy_set amount ((written_iff k v err kc vc entries next).mp written)

end MapRefinement
#audit_local_soroban_theorem MapRefinement.set_exact
#emit_soroban_theorem_type MapRefinement.set_exact
#audit_local_soroban_theorem MapRefinement.try_get_exact
#emit_soroban_theorem_type MapRefinement.try_get_exact
#audit_local_soroban_theorem MapRefinement.get_exact
#emit_soroban_theorem_type MapRefinement.get_exact
#audit_local_soroban_theorem MapRefinement.set_key_failure
#emit_soroban_theorem_type MapRefinement.set_key_failure
#audit_local_soroban_theorem MapRefinement.set_value_failure
#emit_soroban_theorem_type MapRefinement.set_value_failure
#audit_local_soroban_theorem MapRefinement.put_failure
#emit_soroban_theorem_type MapRefinement.put_failure
#audit_local_soroban_theorem MapRefinement.absent
#emit_soroban_theorem_type MapRefinement.absent
#audit_local_soroban_theorem MapRefinement.has_failure
#emit_soroban_theorem_type MapRefinement.has_failure
#audit_local_soroban_theorem MapRefinement.get_failure
#emit_soroban_theorem_type MapRefinement.get_failure
#audit_local_soroban_theorem MapRefinement.conversion_failure
#emit_soroban_theorem_type MapRefinement.conversion_failure
#audit_local_soroban_theorem MapRefinement.set_model
#emit_soroban_theorem_type MapRefinement.set_model
#audit_local_soroban_theorem MapRefinement.try_get_model
#emit_soroban_theorem_type MapRefinement.try_get_model
#audit_local_soroban_theorem MapRefinement.get_model
#emit_soroban_theorem_type MapRefinement.get_model
#audit_local_soroban_theorem MapRefinement.written_iff
#emit_soroban_theorem_type MapRefinement.written_iff
#audit_local_soroban_theorem MapRefinement.roundtrip
#emit_soroban_theorem_type MapRefinement.roundtrip
#audit_local_soroban_theorem MapRefinement.aggregate
#emit_soroban_theorem_type MapRefinement.aggregate
#assert_module_standard_axioms
