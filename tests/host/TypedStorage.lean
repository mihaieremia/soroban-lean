import SorobanLean.SDK.TypedStorageLaws
import SorobanLean.SDK.StructCodec

namespace TypedStorageTests
open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.TypedStorage SorobanLean.SDK.Invocation SorobanLean.SDK.StorageCodecs

def ctx : Context :=
  { storage := ⟨7, fun _ => some .readWrite, 105, 110⟩
    ttlContext := ⟨(), fun _ => none, 105, 110⟩
    source := 4
    time := ⟨100, 200⟩ }

def initial : State :=
  { store := fun _ => none
    auth := SourceAccountAuth.State.start 4 ⟨7, "touch", []⟩ []
    contractTtl := fun _ => none
    events := #[] }

abbrev Record := UInt32 × Bool × Unit

def codec := (StructFields.field "count" ValCodec.u32
  (.field "live" ValCodec.bool .empty)).codec (by decide)

def saved : Cell UInt32 Record :=
  ⟨ctx, .persistent, .tagged1 "Data" .u32, codec, 42⟩

def cache : Cell UInt32 Record := {saved with d := .temporary}

/-- Same encoded key across two storage classes. Prove the final closure
write on arbitrary initial records without evaluating the decoder. -/
theorem closure_overwrite (s : State) (initialValue intermediate finalValue : Record) :
    let start := saved.written s initialValue
    let body := saved.tryUpdate (ε := Unit) fun _ => do
      cache.set intermediate
      saved.set intermediate
      return .ok finalValue
    ∃ t, runTx body start = (.ok (.ok finalValue), t) ∧
      saved.read t = .ok (some finalValue) ∧ cache.read t = .ok (some intermediate) := by
  intro start body
  have initialWrite : (saved.set initialValue).run s = (.ok (), start) :=
    saved.set_exact.mpr ⟨rfl, rfl, rfl⟩
  let a := cache.written start intermediate
  let b := saved.written a intermediate
  let t := saved.written b finalValue
  have cacheWrite : (cache.set intermediate).run start = (.ok (), a) :=
    cache.set_exact.mpr ⟨rfl, rfl, rfl⟩
  have inner : (saved.set intermediate).run a = (.ok (), b) :=
    saved.set_exact.mpr ⟨rfl, rfl, rfl⟩
  have outer : (saved.set finalValue).run b = (.ok (), t) :=
    saved.set_exact.mpr ⟨rfl, rfl, rfl⟩
  have run : body.run start = (.ok (.ok finalValue), t) := by
    refine saved.tryUpdate_success.mpr ⟨_, b, saved.set_readback initialWrite, ?_, outer⟩
    simp only [Cell.bind_run, cacheWrite, inner]
    rfl
  have diff : cache.slot ≠ saved.slot := fun h => by
    have d : Storage.Durability.temporary = .persistent := congrArg Storage.Slot.durability h
    contradiction
  refine ⟨t, ?_, saved.set_readback outer, ?_⟩
  · rw [runTx, run]
  · rw [saved.set_frame cache diff outer, saved.set_frame cache diff inner]
    exact cache.set_readback cacheWrite

theorem corrupt_value_stops_before_callback :
    let bad := {initial with store := fun _ => some ⟨.bool true, some 125⟩}
    let body := saved.update fun _ => do
      cache.set (1, true, ())
      return (0, false, ())
    saved.present bad = .ok true ∧ body.run bad = (.error HostError.unexpectedType, bad) :=
  ⟨rfl, rfl⟩

theorem cache_too_long_rolls_back :
    let body := do
      cache.set (5, true, ())
      cache.extendTtl 10 101
    let (result, after) := runTx body initial
    result = .error (HostError.ofStorageError .invalidAction) ∧
      after.store = initial.store ∧ after.contractTtl = initial.contractTtl :=
  by
    let a := cache.written initial (5, true, ())
    have h : (cache.set (5, true, ())).run initial = (.ok (), a) :=
      cache.set_exact.mpr ⟨rfl, rfl, rfl⟩
    have denied : (cache.extendTtl 10 101).run a = (.error (.hostError 3 6), a) := by
      refine cache.extend_failure.mpr ⟨?_, rfl⟩
      have here : projectStorage a.contractTtl a.store cache.slot =
          some ⟨codec.encode (5, true, ()), some 105⟩ := Storage.update_slot_same _ _ _
      rw [FrameTtl.step, FrameTtl.dataUpdate, Storage.extend_contract_data_ttl_spec]
      simp only [Storage.prepareTtl, ← show cache.slot =
        cache.ctx.storage.slot cache.d (cache.kc.encode cache.key) from rfl, here]
      rfl
    simp only [runTx, Cell.bind_run, h, denied]
    exact ⟨rfl, rfl, rfl⟩

theorem limited_preserves_data :
    let body := do
      saved.set (5, true, ())
      saved.extendTtlWithLimits rfl 60 10 20
    let (result, after) := runTx body initial
    result = .ok () ∧ after.store saved.slot = some ⟨codec.encode (5, true, ()), some 130⟩ :=
  by
    let a := saved.written initial (5, true, ())
    have h : (saved.set (5, true, ())).run initial = (.ok (), a) :=
      saved.set_exact.mpr ⟨rfl, rfl, rfl⟩
    let m := projectStorage a.contractTtl a.store
    let next := Storage.updateSlot m saved.slot (some ⟨codec.encode (5, true, ()), some 130⟩)
    let t := {a with store := next, contractTtl := projectReferences next a.contractTtl}
    have live : (saved.extendTtlWithLimits rfl 60 10 20).run a = (.ok (), t) := by
      apply Cell.change_success.mpr
      have here : projectStorage a.contractTtl a.store saved.slot =
          some ⟨codec.encode (5, true, ()), some 110⟩ := Storage.update_slot_same _ _ _
      rw [FrameTtl.step, FrameTtl.dataUpdate, Storage.extend_contract_data_ttl_v2_spec]
      simp only [Storage.prepareTtl, ← show saved.slot =
        saved.ctx.storage.slot saved.d (saved.kc.encode saved.key) from rfl, here]
      rfl
    simp only [runTx, Cell.bind_run, h, live]
    exact ⟨True.intro, Storage.update_slot_same _ _ _⟩

theorem rejected_closure_keeps_side_effect :
    let body := saved.tryUpdate (ε := UInt32) fun _ => do
      cache.set (7, false, ())
      return .error 26
    let (result, after) := runTx body initial
    result = .ok (.error 26) ∧ after.store saved.slot = none ∧
      after.store cache.slot = some ⟨codec.encode (7, false, ()), some 105⟩ :=
  ⟨rfl, rfl, Storage.update_slot_same _ _ _⟩

end TypedStorageTests
#assert_module_standard_axioms
