import SorobanLean.SDK.TypedStorage
import SorobanLean.SDK.CollectionProjection

/-! The storage wrapper checks the outer map. Only a selected value is decoded.
A successful canonical whole-map read implies the same raw map is present. -/
namespace SorobanLean.SDK.TypedStorage
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK.StorageCodecs

variable {K A V : Type} (ctx : Context) (d : Host.Storage.Durability) (kc : KeyCodec K)
    (key : K) (ak : ValCodec A) (vc : ValCodec V) (s : State)

theorem outer_of_typed {xs : OrderedMap ak V}
    (h : ledgerGet ctx s d kc (ValCodec.sdkMap ak vc) key = .ok (some xs)) :
    ledgerGet ctx s d kc StoredMap.outer key = .ok (some (OrderedMap.entries ak vc xs)) := by
  simp only [ledgerGet, SDK.Storage.get, SDK.Storage.has, toStorageCodec] at h ⊢
  cases has : Host.Storage.hasContractData ctx.storage s.store d (kc.encode key) with
  | error e => simp [has, Except.mapError] at h
  | ok flag =>
    cases flag with
    | false => simp [has, Except.mapError] at h
    | true =>
      simp only [has] at h ⊢
      cases get : Host.Storage.getContractData ctx.storage s.store d (kc.encode key) with
      | error e => simp [get, Except.mapError] at h
      | ok raw =>
        simp only [get] at h ⊢
        cases dec : (ValCodec.sdkMap ak vc).decode raw with
        | error e => simp [dec, Except.map, Except.mapError] at h
        | ok ys =>
          have eq := (ValCodec.sdkMap_exact ak vc).mp dec
          simp [dec, Except.map, Except.mapError] at h
          subst ys
          rw [← eq]
          rfl

theorem absent_map_key {xs : CollectionAbi.Entries} {q : RuntimeVal}
    (ordered : CollectionAbi.Ordered xs) (missing : ∀ v, (q, v) ∉ xs) :
    CollectionAbi.mapHas xs q = .ok false := by
  have total : ∃ b, CollectionAbi.mapHas xs q = .ok b := by
    unfold CollectionAbi.mapHas MapModel.has MapModel.find
    cases VectorModel.binarySearchRange
      (fun p : RuntimeVal × RuntimeVal => CollectionAbi.cmp (ε := Empty) p.1 q)
      xs.toArray 0 xs.length (by simp) with
    | error err => exact nomatch err
    | ok r => exact ⟨_, rfl⟩
  obtain ⟨b, found⟩ := total
  cases b with
  | false => exact found
  | true =>
    obtain ⟨v, h⟩ := CollectionAbi.mapHas_iff_get.mp found
    exact False.elim (missing v ((CollectionAbi.mapGet_iff_mem ordered).mp h))

end SorobanLean.SDK.TypedStorage
#assert_module_standard_axioms
