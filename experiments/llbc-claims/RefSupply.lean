import PoolAeneas
import SorobanLeanAeneas.ResultLemmas

/-! # Draft-to-extraction bridge

A keyed-member draft states `post.m = pre.m + Σ ± delta` about a straight-line model that
SRBL builds from the source. The bridge states the same fact about the Aeneas extraction of the
endpoint. The extracted closure is copied with its entry read and entry write as parameters
`read` and `write`. The obligation is

    root read write args = ok r →
      root read (guard P write) args = ok r

where `guard P write` panics unless the written entry satisfies `P`. A guarded write that leaves
a successful call unchanged means that every write on that call satisfies `P`, for every `write`.

This file holds the lemmas and tactics that discharge such obligations: `guard`, the delta facts
of `Option::unwrap`, `lift` and checked integer addition and subtraction, and `draft_bridge`,
which walks the shared prefix of the two calls and closes the guarded write. -/

namespace SorobanLeanAeneas.DraftBridge

open Aeneas Aeneas.Std Result

/-- The write `w`, guarded by `P` on the written value. -/
def guard {S K V : Type _} (P : V → Prop) [DecidablePred P] (w : S → K → V → Result Unit) :
    S → K → V → Result Unit :=
  fun s k v => if P v then w s k v else fail .panic

theorem guard_of {S K V : Type _} {P : V → Prop} [DecidablePred P] {w : S → K → V → Result Unit}
    {s : S} {k : K} {v : V} (hp : P v) : guard P w s k v = w s k v := by
  simp [guard, hp]

theorem unwrap_eq_ok {α : Type _} {o : Option α} {y : α}
    (h : core.option.Option.unwrap o = ok y) : o = some y := by
  cases o <;> simp_all [core.option.Option.unwrap]

theorem lift_eq_ok {α : Type _} {x y : α} (h : lift x = ok y) : x = y := by
  simpa [lift] using h

theorem checked_add_val {ty} {a b z : IScalar ty}
    (h : core.num.checked_add_IScalar a b = some z) : z.val = a.val + b.val := by
  have s := core.num.checked_add_IScalar_bv_spec a b; rw [h] at s; exact s.2.2.1

theorem checked_sub_val {ty} {a b z : IScalar ty}
    (h : core.num.checked_sub_IScalar a b = some z) : z.val = a.val - b.val := by
  have s := core.num.checked_sub_IScalar_bv_spec a b; rw [h] at s; exact s.2.2.1

theorem checked_add_uval {ty} {a b z : UScalar ty}
    (h : core.num.checked_add_UScalar a b = some z) : z.val = a.val + b.val := by
  have s := core.num.checked_add_UScalar_bv_spec a b; rw [h] at s; exact s.2.1

theorem checked_sub_uval {ty} {a b z : UScalar ty}
    (h : core.num.checked_sub_UScalar a b = some z) : z.val = a.val - b.val := by
  have s := core.num.checked_sub_UScalar_bv_spec a b; rw [h] at s; exact s.2.1

end SorobanLeanAeneas.DraftBridge

set_option hygiene false in
/-- Walk the shared prefix of `h : f write = ok r` and the goal `f (guard P write) = ok r`,
then derive the delta facts and close the guarded write. -/
macro "draft_bridge" : tactic => `(tactic| (
  repeat (first
    | (obtain ⟨_, hx, h⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h
       simp only [hx, Aeneas.Std.bind_ok] at h ⊢))
  repeat (first
    | (have := SorobanLeanAeneas.DraftBridge.unwrap_eq_ok ‹core.option.Option.unwrap _ = ok _›
       clear ‹core.option.Option.unwrap _ = ok _›)
    | (have := SorobanLeanAeneas.DraftBridge.lift_eq_ok ‹lift _ = ok _›
       clear ‹lift _ = ok _›))
  try simp_all only [Option.some.injEq]
  try subst_vars
  rw [SorobanLeanAeneas.DraftBridge.guard_of] <;> first
    | exact h
    | (first
        | have := SorobanLeanAeneas.DraftBridge.checked_add_val (by assumption)
        | have := SorobanLeanAeneas.DraftBridge.checked_sub_val (by assumption)
        | have := SorobanLeanAeneas.DraftBridge.checked_add_uval (by assumption)
        | have := SorobanLeanAeneas.DraftBridge.checked_sub_uval (by assumption)
        | skip)
      simp only at *
      omega))
open Aeneas Aeneas.Std Result Aeneas.Data.Coinductive Lean.Order

namespace DB
unseal Result in
/-- The Rust effects with failure allowed: partial correctness that also tolerates panics. -/
@[reducible] def failWP : EffectWP RustEffect where
  State := Unit
  wp effect _ _ := match effect with | .fail _ => True

instance : EffectWP.Monotonic failWP where
  wp_monotonic := by intro e; cases e; intros; trivial

instance : EffectWP.Conjunctive failWP where
  wp_conj := by intro e; cases e; intros; trivial

unseal Result in
def okSpec {α} (m : Result α) (p : α → Prop) : Prop := DWLP failWP m (fun v _ => p v) ()

unseal Result in
theorem okSpec_ok {α} {x : α} {p : α → Prop} : okSpec (ok x) p ↔ p x := DWLP.ret_iff

unseal Result in
theorem okSpec_of_eq {α} {m : Result α} {p : α → Prop} {r : α} (h : okSpec m p) (he : m = ok r) : p r := by
  subst he; exact okSpec_ok.mp h

unseal Result in
theorem okSpec_of {α} {m : Result α} {p : α → Prop} (h : ∀ r, m = ok r → p r) : okSpec m p := by
  unfold okSpec
  cases m using Result.cases with
  | ret r => exact DWLP.ret_iff.mpr (h r rfl)
  | vis e k => cases e; exact DWLP.vis (by trivial)
  | div => exact DWLP.div

unseal Result in
theorem okSpec_bind {α β} {m : Result α} {k : α → Result β} {pm : α → Prop} {pk : β → Prop}
    (hm : okSpec m pm) (hk : ∀ x, pm x → okSpec (k x) pk) : okSpec (Std.bind m k) pk :=
  DWLP.bind (k := k) hm fun v _ => hk v

unseal Result in
theorem okSpec_admissible {α} (p : α → Prop) : admissible (fun m : Result α => okSpec m p) :=
  DWLP.admissible failWP (fun v _ => p v) ()


/-- A successful loop ends in a state reached through invariant-preserving iterations. -/
theorem loop_ok_inv {α β} (body : α → Result (ControlFlow α β)) (inv : α → Prop) (post : β → Prop)
    (hb : ∀ x r, inv x → body x = ok r →
      match r with | .cont x' => inv x' | .done y => post y)
    {x : α} (hx : inv x) {r : β} (h : loop body x = ok r) : post r := by
  have key : ∀ x, inv x → okSpec (loop body x) post := by
    refine loop.fixpoint_induct body (motive := fun f => ∀ x, inv x → okSpec (f x) post) ?_ ?_
    · exact admissible_pi _ fun x => admissible_pi _ fun _ =>
        admissible_apply (fun _ m => okSpec m post) x (okSpec_admissible post)
    · intro f ih x hx
      refine okSpec_bind (pm := fun r => match r with | .cont x' => inv x' | .done y => post y)
        (okSpec_of fun r hr => hb x r hx hr) ?_
      intro r hr
      cases r with
      | cont x' => exact ih x' hr
      | done y => exact okSpec_ok.mpr hr
  exact okSpec_of_eq (key x hx) h
end DB

open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 4000000
namespace Ref
open pool_aeneas
def C.pool_aeneas.market_cache.Cache.commit
  (read : pool_soroban_sdk_aeneas_shim.Env → types.pool.HubAssetKey → Result types.pool.PoolStateRaw)
  (write : pool_soroban_sdk_aeneas_shim.Env → types.pool.HubAssetKey → types.pool.PoolStateRaw → Result Unit)
  (self : market_cache.Cache) : Result types.pool.MarketStateSnapshot := do
  let i ← math.fp.Ray.raw self.supplied
  let i1 ← math.fp.Ray.raw self.borrowed
  let i2 ← math.fp.Ray.raw self.revenue
  let i3 ← math.fp.Ray.raw self.borrow_index
  let i4 ← math.fp.Ray.raw self.supply_index
  write self.env self.hub_asset
    {
      supplied := i,
      borrowed := i1,
      revenue := i2,
      borrow_index := i3,
      supply_index := i4,
      last_timestamp := self.last_timestamp,
      cash := self.cash
    }
  market_cache.report.Cache.snapshot self


def C.pool_aeneas.market_cache.Cache.load
  (read : pool_soroban_sdk_aeneas_shim.Env → types.pool.HubAssetKey → Result types.pool.PoolStateRaw)
  (write : pool_soroban_sdk_aeneas_shim.Env → types.pool.HubAssetKey → types.pool.PoolStateRaw → Result Unit)
  (env : pool_soroban_sdk_aeneas_shim.Env) (hub_asset : types.pool.HubAssetKey)
  :
  Result market_cache.Cache
  := do
  let raw_params ← storage.read_params env hub_asset
  let raw_state ← read env hub_asset
  storage.renew_market env hub_asset
  let state ←
    types.pool.PoolState.Insts.CoreConvertFromShared0PoolStateRaw.from
      raw_state
  let params ←
    types.pool.MarketParams.Insts.CoreConvertFromShared0MarketParamsRaw.from
      raw_params
  let time ← time.now_ms env
  let e ← pool_soroban_sdk_aeneas_shim.Env.Insts.CoreCloneClone.clone env
  let hak ← types.pool.HubAssetKey.Insts.CoreCloneClone.clone hub_asset
  ok
    {
      env := e,
      hub_asset := hak,
      params,
      last_timestamp := state.last_timestamp,
      current_timestamp := time,
      supplied := state.supplied,
      borrowed := state.borrowed,
      revenue := state.revenue,
      borrow_index := state.borrow_index,
      supply_index := state.supply_index,
      cash := state.cash
    }


def C.pool_aeneas.ops.synced_market
  (read : pool_soroban_sdk_aeneas_shim.Env → types.pool.HubAssetKey → Result types.pool.PoolStateRaw)
  (write : pool_soroban_sdk_aeneas_shim.Env → types.pool.HubAssetKey → types.pool.PoolStateRaw → Result Unit)
  (env : pool_soroban_sdk_aeneas_shim.Env) (hub_asset : types.pool.HubAssetKey)
  :
  Result market_cache.Cache
  := do
  let cache ← (C.pool_aeneas.market_cache.Cache.load read write) env hub_asset
  interest.global_sync env cache


def C.pool_aeneas.ops.load_leg
  (read : pool_soroban_sdk_aeneas_shim.Env → types.pool.HubAssetKey → Result types.pool.PoolStateRaw)
  (write : pool_soroban_sdk_aeneas_shim.Env → types.pool.HubAssetKey → types.pool.PoolStateRaw → Result Unit)
  (env : pool_soroban_sdk_aeneas_shim.Env) (action : types.pool.PoolAction) :
  Result (market_cache.Cache × math.fp.Ray)
  := do
  validation.require_nonneg_amount env action.amount
  validation.require_nonneg_amount env action.position.scaled_amount
  let cache ← (C.pool_aeneas.ops.synced_market read write) env action.hub_asset
  let r ←
    math.fp.Ray.from (core.convert.IntoFrom (core.convert.FromSame Std.I128))
      action.position.scaled_amount
  ok (cache, r)


def C.pool_aeneas.ops.supply.apply
  (read : pool_soroban_sdk_aeneas_shim.Env → types.pool.HubAssetKey → Result types.pool.PoolStateRaw)
  (write : pool_soroban_sdk_aeneas_shim.Env → types.pool.HubAssetKey → types.pool.PoolStateRaw → Result Unit)
  (env : pool_soroban_sdk_aeneas_shim.Env) (entry : types.pool.PoolSupplyEntry)
  :
  Result (types.pool.PoolPositionMutation × types.pool.MarketStateSnapshot)
  := do
  let (cache, position) ← (C.pool_aeneas.ops.load_leg read write) env entry.action
  guards.require_backed_market env cache
  let minted ←
    market_cache.scale.Cache.calculate_scaled_supply cache entry.action.amount
  if entry.action.amount = 0#i128
  then ok ()
  else do
       let i ← math.fp.Ray.raw minted
       massert (i > 0#i128)
  let position1 ← math.fp.Ray.checked_add position env minted
  let cache1 ← market_cache.shares.Cache.mint_supply cache minted
  guards.require_within_entry_ceiling env cache1
  let cache2 ← market_cache.cash.Cache.credit_cash cache1 entry.action.amount
  let snapshot ← (C.pool_aeneas.market_cache.Cache.commit read write) cache2
  let ppm ←
    market_cache.report.Cache.position_mutation cache2 position1
      entry.action.amount
  ok (ppm, snapshot)


theorem supply_claim : ∀ (env : pool_soroban_sdk_aeneas_shim.Env) (entry : types.pool.PoolSupplyEntry)
    (read : pool_soroban_sdk_aeneas_shim.Env → types.pool.HubAssetKey → Result types.pool.PoolStateRaw)
    (write : pool_soroban_sdk_aeneas_shim.Env → types.pool.HubAssetKey → types.pool.PoolStateRaw → Result Unit)
    (st : types.pool.PoolStateRaw) (r : types.pool.PoolPositionMutation × types.pool.MarketStateSnapshot),
    (∀ e k, read e k = ok st) →
    C.pool_aeneas.ops.supply.apply read write env entry = ok r →
    C.pool_aeneas.ops.supply.apply read (SorobanLeanAeneas.DraftBridge.guard
      (fun v : types.pool.PoolStateRaw => v.cash.val = st.cash.val + entry.action.amount.val) write) env entry = ok r := by
  intro env entry read write st r hread h
  simp only [C.pool_aeneas.market_cache.Cache.commit, C.pool_aeneas.market_cache.Cache.load, C.pool_aeneas.ops.load_leg, C.pool_aeneas.ops.supply.apply, C.pool_aeneas.ops.synced_market, hread] at h ⊢
  simp only [Aeneas.Std.bind_tc_eq, Aeneas.Std.bind_assoc] at h ⊢
  repeat (first
    | (obtain ⟨x, hx, h⟩ := SorobanLeanAeneas.ResultLemmas.bind_eq_ok h
       simp only [hx, Aeneas.Std.bind_ok, Function.uncurry_apply_pair] at h ⊢))
  set_option pp.explicit true in trace_state
  done
end Ref
