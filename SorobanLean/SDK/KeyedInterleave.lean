import SorobanLean.SDK.KeyedHistory

/-! Adaptive histories with modeled invoke and tryInvoke calls. The caller
must establish the slot frame on successful child executions. Failed children
and failed outer transactions restore the slot without such a premise. -/
namespace SorobanLean.SDK.TypedStorage.KeyedHistory.Interleave
open SorobanLean.Host SorobanLean.Host.LedgerState SorobanLean.SDK.Invocation

variable {K V A X : Type} (c : Cell K V)

structure External where
  target : Auth.Invocation RuntimeVal
  body : Context → Action RuntimeVal
  recover : Bool

def External.action (ctx : Context) (x : External) : Action RuntimeVal :=
  if x.recover then tryInvoke ctx x.target x.body else invoke ctx x.target x.body

def Framed (x : External) : Prop :=
  ∀ s v t, (x.body (c.ctx.forContract x.target.contract)).run s = (.ok v, t) →
    t.store c.slot = s.store c.slot

theorem external_slot (x : External) (frame : Framed c x) (s : State) :
    (runTx (x.action c.ctx) s).2.store c.slot = s.store c.slot := by
  have raw : ∀ v t, call .prohibited x.target.contract x.target.function x.target.args
      (x.body (c.ctx.forContract x.target.contract)) s = (.ok v, t) →
      t.store c.slot = s.store c.slot := by
    intro v t h
    simp only [call, ExceptT.run] at h
    split at h
    · cases h
    · generalize child : x.body (c.ctx.forContract x.target.contract) (pushAuthFrame ⟨x.target.contract, x.target.function, x.target.args⟩ s) = p at h
      obtain ⟨r, u⟩ := p
      cases r with
      | error => cases h
      | ok val =>
        cases h
        exact frame (pushAuthFrame x.target s) v u child
  have failed : ∀ e t, call .prohibited x.target.contract x.target.function x.target.args
      (x.body (c.ctx.forContract x.target.contract)) s = (.error e, t) →
      t.store c.slot = s.store c.slot := by
    intro e t h
    simp only [call, ExceptT.run] at h
    split at h
    · cases h; rfl
    · generalize child : x.body (c.ctx.forContract x.target.contract) (pushAuthFrame ⟨x.target.contract, x.target.function, x.target.args⟩ s) = p at h
      obtain ⟨r, u⟩ := p
      cases r <;> cases h
      rfl
  cases h : call .prohibited x.target.contract x.target.function x.target.args
      (x.body (c.ctx.forContract x.target.contract)) s with
  | mk r t =>
    cases r with
    | ok v =>
      cases mode : x.recover <;>
        simp only [runTx, External.action, mode, Bool.false_eq_true, ite_false, ite_true,
          ExceptT.run, invoke, tryInvoke, tryCall, h] <;> exact raw _ _ h
    | error e =>
      cases mode : x.recover <;> cases code : e.recoveryCode <;>
        simp only [runTx, External.action, mode, Bool.false_eq_true, ite_false, ite_true,
          ExceptT.run, invoke, tryInvoke, tryCall, h, code] <;> first | rfl | exact failed _ _ h

abbrev Read (V : Type) := Except HostError (Option V)
abbrev Response := Except HostError RuntimeVal

inductive Script (A X V : Type) where
  | done
  | write (a : A) (next : Outcome → Script A X V)
  | query (next : Read V → Script A X V)
  | external (x : X) (next : Response → Script A X V)

inductive Receipt (A X V : Type) where
  | write (a : A) (result : Outcome)
  | query (result : Read V)
  | external (x : X) (result : Response)

variable (action : A → Action Unit) (external : X → External)
    (getter : Action (Option V)) (edit : A → Edit K V)

def executeScript : Script A X V → State → List (Receipt A X V) × State
  | .done, s => ([], s)
  | .write a next, s =>
    let (r, t) := runTx (action a) s
    let (rs, u) := executeScript (next r) t
    (.write a r :: rs, u)
  | .query next, s =>
    let (r, t) := runTx getter s
    let (rs, u) := executeScript (next r) t
    (.query r :: rs, u)
  | .external x next, s =>
    let (r, t) := runTx ((external x).action c.ctx) s
    let (rs, u) := executeScript (next r) t
    (.external x r :: rs, u)

def agrees : List (Receipt A X V) → Read V → Read V → Prop
  | [], old, last => last = old
  | .write a r :: rs, old, last => agrees rs (predict c (edit a) r old) last
  | .query r :: rs, old, last => r = old ∧ agrees rs old last
  | .external _ _ :: rs, old, last => agrees rs old last

theorem adaptive
    (writes : ∀ a, action a = applyEdit c (edit a))
    (reads : getter = c.get)
    (frames : ∀ x, Framed c (external x))
    (xs : Script A X V) (s : State) :
    let (rs, t) := executeScript c action external getter xs s
    agrees c edit rs (c.read s) (c.read t) := by
  induction xs generalizing s with
  | done => exact Eq.refl _
  | write a next ih =>
    generalize h : runTx (action a) s = p
    obtain ⟨r, t⟩ := p
    simp only [executeScript, h, agrees]
    rw [writes] at h
    rw [← step c _ h]
    exact ih r t
  | query next ih =>
    have result : (runTx getter s).1 = c.read s := by
      rw [reads, runTx, Cell.get_run]
      cases c.read s <;> rfl
    have same : c.read (runTx getter s).2 = c.read s := by
      rw [reads, runTx, Cell.get_run]
      cases h : c.read s <;> exact h
    simp only [executeScript, agrees]
    refine ⟨result, ?_⟩
    have tail := ih (runTx getter s).1 (runTx getter s).2
    rw [same] at tail
    exact tail
  | external x next ih =>
    let p := runTx ((external x).action c.ctx) s
    have same : c.read p.2 = c.read s :=
      StorageCodecs.ledgerGet_congr_slot _ _ _ _ _ _ _ (external_slot c _ (frames x) s)
    have tail := ih p.1 p.2
    rw [same] at tail
    exact tail

/-- A direct setter or removal in a different contract namespace. The
child context is provided by invoke, including its storage footprint. -/
def foreignEdit {L W : Type} (target : Auth.Invocation RuntimeVal) (recover : Bool)
    (base : Cell L W) (x : Edit L W) : External :=
  ⟨target, fun ctx => do
    applyEdit {base with ctx := ctx} x
    pure .void, recover⟩

private theorem void_commit {a : Action Unit} {s t : State} {v : RuntimeVal}
    (ok : (a >>= fun _ => pure RuntimeVal.void : Action RuntimeVal).run s = (.ok v, t)) :
    a.run s = (.ok (), t) := by
  simp only [ExceptT.run_bind] at ok
  simp only [bind, StateT.bind] at ok
  cases h : a.run s with
  | mk r u =>
    rw [h] at ok
    cases r with
    | error => cases ok
    | ok =>
      change (Except.ok (ε := HostError) RuntimeVal.void, u) = (Except.ok v, t) at ok
      cases ok
      rfl

/-- A successful child preserves the read predicate. Rollback and recovery
preserve it independently of the child. -/
theorem external_preserves (x : External) (P : Read V → Prop)
    (preserve : ∀ s v t, (x.body (c.ctx.forContract x.target.contract)).run s = (.ok v, t) →
      P (c.read s) → P (c.read t)) (s : State) (initial : P (c.read s)) :
    P (c.read (runTx (x.action c.ctx) s).2) := by
  have raw : ∀ v t, call .prohibited x.target.contract x.target.function x.target.args
      (x.body (c.ctx.forContract x.target.contract)) s = (.ok v, t) →
      P (c.read t) := by
    intro v t h
    simp only [call, ExceptT.run] at h
    split at h
    · cases h
    · generalize child : x.body (c.ctx.forContract x.target.contract) (pushAuthFrame ⟨x.target.contract, x.target.function, x.target.args⟩ s) = p at h
      obtain ⟨r, u⟩ := p
      cases r with
      | error => cases h
      | ok val =>
        cases h
        exact preserve (pushAuthFrame x.target s) v u child initial
  have failed : ∀ e t, call .prohibited x.target.contract x.target.function x.target.args
      (x.body (c.ctx.forContract x.target.contract)) s = (.error e, t) →
      P (c.read t) := by
    intro e t h
    simp only [call, ExceptT.run] at h
    split at h
    · cases h; exact initial
    · generalize child : x.body (c.ctx.forContract x.target.contract) (pushAuthFrame ⟨x.target.contract, x.target.function, x.target.args⟩ s) = p at h
      obtain ⟨r, u⟩ := p
      cases r <;> cases h
      exact initial
  cases h : call .prohibited x.target.contract x.target.function x.target.args
      (x.body (c.ctx.forContract x.target.contract)) s with
  | mk r t =>
    cases r with
    | ok v =>
      cases mode : x.recover <;>
        simp only [runTx, External.action, mode, Bool.false_eq_true, ite_false, ite_true,
          ExceptT.run, invoke, tryInvoke, tryCall, h] <;> exact raw _ _ h
    | error e =>
      cases mode : x.recover <;> cases code : e.recoveryCode <;>
        simp only [runTx, External.action, mode, Bool.false_eq_true, ite_false, ite_true,
          ExceptT.run, invoke, tryInvoke, tryCall, h, code] <;> first | exact initial | exact failed _ _ h

theorem same_edit_preserves (target : Auth.Invocation RuntimeVal) (recover : Bool)
    (x : Edit K V) (same : c.ctx.contractId = target.contract)
    (P : Read V → Prop) (write : P (.ok x.value)) (s : State) (initial : P (c.read s)) :
    P (c.read (runTx ((foreignEdit target recover c x).action c.ctx) s).2) := by
  apply external_preserves c _ P _ s initial
  intro pre v post ok before
  have ctx : c.ctx.forContract target.contract = c.ctx := by rw [← same]; rfl
  change (applyEdit {c with ctx := c.ctx.forContract target.contract} x >>= fun _ =>
    pure (RuntimeVal.void) : Action RuntimeVal).run pre = (.ok v, post) at ok
  rw [ctx] at ok
  have ran : (applyEdit c x).run pre = (.ok (), post) := void_commit ok
  have tx : runTx (applyEdit c x) pre = (.ok (), post) := by rw [runTx, ran]
  rw [step c x tx]
  unfold predict
  simp only
  split <;> assumption

theorem foreign_frame {L W : Type} (target : Auth.Invocation RuntimeVal) (recover : Bool)
    (base : Cell L W) (x : Edit L W)
    (different : c.ctx.storage.currentContract ≠ target.contract) :
    Framed c (foreignEdit target recover base x) := by
  intro s v t ok
  let child : Cell L W := { base with ctx := c.ctx.forContract target.contract, key := x.key }
  have ne : c.slot ≠ child.slot := fun eq => different (congrArg Storage.Slot.contract eq)
  change (applyEdit {base with ctx := c.ctx.forContract target.contract} x >>= fun _ =>
    pure (RuntimeVal.void) : Action RuntimeVal).run s = (.ok v, t) at ok
  have h := void_commit ok
  unfold applyEdit at h
  cases hv : x.value with
  | none =>
    rw [hv] at h
    exact (Host.Storage.del_contract_data_effect _ _ _ _ _ (child.remove_effect h).1).2 _ ne
  | some w =>
    rw [hv] at h
    exact (EffectfulStorage.stored_value (kc := child.kc) (vc := child.vc)
      (child.set_success.mp h)).2.2.1 _ ne
end SorobanLean.SDK.TypedStorage.KeyedHistory.Interleave
#assert_module_standard_axioms
