import SorobanLean.SDK.InstalledHistory

/-! Lift a predicate on the complete cell read across an installed history.
Only receipt boundaries, matching successful edits and same-contract external
calls need additional reasoning. The caller must justify snapshot changes. -/
namespace SorobanLean.SDK.PinnedDispatch.History
open SorobanLean.Host SorobanLean.Host.LedgerState TypedStorage TypedStorage.KeyedHistory

variable {K V A : Type} {pin : ContractTtl.Hash} {cell : Context → Cell K V}
    {action : Context → A → Invocation.Action Unit}
    {invoke : Context → Dispatch.Target → Bool → State → Option (Except HostError RuntimeVal) × State}
    {edit : Context → A → Edit K V} {canonical : Dispatch.Target → Prop}

def observe (c : Context → Cell K V) (s : Snapshot) := (c s.ctx).read s.state

theorem Checked.preserve {s t : Snapshot} {rs : List (Receipt A V)}
    (checked : Checked (spec pin cell action invoke edit canonical) s rs t)
    (P : Except HostError (Option V) → Prop) (initial : P (observe cell s))
    (boundary : ∀ pre post, Receipt.boundary pre post ∈ rs →
      P (observe cell pre) → P (observe cell post))
    (write : ∀ ctx a, Receipt.call (.write a) (.write (.ok ())) ∈ rs →
      (cell ctx).key = (edit ctx a).key → P (.ok (edit ctx a).value))
    (same : ∀ ctx i recover pre r post, Receipt.call (.external i recover) (.external r) ∈ rs →
      ctx.contractId = i.contract → invoke ctx i recover pre = (some r, post) →
      P ((cell ctx).read pre) → P ((cell ctx).read post)) :
    P (observe cell t) := by
  induction checked with
  | done => exact initial
  | @boundary pre post logs last _ ih =>
    apply ih (boundary _ _ (by simp) initial)
    · exact fun a b h => boundary a b (List.mem_cons_of_mem _ h)
    · exact fun ctx a h => write ctx a (List.mem_cons_of_mem _ h)
    · exact fun ctx i mode x r y h => same ctx i mode x r y (List.mem_cons_of_mem _ h)
  | @call q pre r post logs last one _ ih =>
    apply ih
    · obtain ⟨eq, fact⟩ := one
      unfold observe at initial ⊢
      rw [eq]
      have unchanged (h : post.state.store (cell pre.ctx).slot = pre.state.store (cell pre.ctx).slot) :
          P ((cell pre.ctx).read post.state) := by
        have eqRead : (cell pre.ctx).read post.state = (cell pre.ctx).read pre.state :=
          StorageCodecs.ledgerGet_congr_slot _ _ _ _ _ _ _ h
        rw [eqRead]
        exact initial
      cases q <;> cases r <;> simp only at fact
      all_goals try contradiction
      all_goals try exact (by rw [fact.1]; exact initial)
      · obtain ⟨_, run, prediction⟩ := fact
        rw [prediction]
        unfold predict
        split
        · exact initial
        · split
          · rename_i h
            exact write _ _ (by simp) ((cell _).kc.injective h)
          · exact initial
      · obtain ⟨_, _, store, _⟩ := fact
        exact unchanged (congrFun store _)
      · obtain ⟨_, _, run, frame⟩ := fact
        apply Classical.byCases (p := pre.ctx.contractId = _)
        · intro hit
          exact same _ _ _ _ _ _ (by simp) hit run initial
        · intro hit; exact unchanged (frame hit)
    · exact fun a b h => boundary a b (List.mem_cons_of_mem _ h)
    · exact fun ctx a h => write ctx a (List.mem_cons_of_mem _ h)
    · exact fun ctx i mode x r y h => same ctx i mode x r y (List.mem_cons_of_mem _ h)

end SorobanLean.SDK.PinnedDispatch.History
#assert_module_standard_axioms
