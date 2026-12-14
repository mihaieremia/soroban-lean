import SorobanLean.SDK.PinnedDispatch

/-! Recheck the installed bytes at each invocation. Ledger boundaries are
explicit inputs and may change code, context and storage. No authenticity
or ledger advancement semantics are assumed for those snapshots. -/
namespace SorobanLean.SDK.PinnedDispatch.History
open SorobanLean.Host SorobanLean.Host.LedgerState TypedStorage TypedStorage.KeyedHistory

variable {K V A : Type}

structure Snapshot where
  ctx : Context
  state : State

inductive Request (A : Type) where
  | write (a : A)
  | query
  | external (target : Dispatch.Target) (recover : Bool)

inductive Result (V : Type) where
  | rejected
  | write (result : Outcome)
  | query (result : Except HostError (Option V))
  | external (result : Except HostError RuntimeVal)

inductive Script (A V : Type) where
  | done
  | send (request : Request A) (next : Result V → Script A V)
  | boundary (update : Snapshot → Snapshot) (next : Script A V)

inductive Receipt (A V : Type) where
  | call (request : Request A) (result : Result V)
  | boundary (before after : Snapshot)

abbrev Step (A V : Type) := Request A → Snapshot → Result V × Snapshot

def execute (step : Step A V) : Script A V → Snapshot → List (Receipt A V) × Snapshot
  | .done, s => ([], s)
  | .boundary update next, s =>
    let t := update s
    let (rs, u) := execute step next t
    (.boundary s t :: rs, u)
  | .send q next, s =>
    let (r, t) := step q s
    let (rs, u) := execute step (next r) t
    (.call q r :: rs, u)

inductive Checked (spec : Request A → Snapshot → Result V → Snapshot → Prop) :
    Snapshot → List (Receipt A V) → Snapshot → Prop where
  | done (s) : Checked spec s [] s
  | boundary {s t rs u} : Checked spec t rs u → Checked spec s (.boundary s t :: rs) u
  | call {q s r t rs u} :
      spec q s r t → Checked spec t rs u → Checked spec s (.call q r :: rs) u

theorem verify (step : Step A V) (spec : Request A → Snapshot → Result V → Snapshot → Prop)
    (one : ∀ q s r t, step q s = (r, t) → spec q s r t)
    (xs : Script A V) (s : Snapshot) :
    let (rs, t) := execute step xs s
    Checked spec s rs t := by
  induction xs generalizing s with
  | done => exact .done s
  | boundary update next ih =>
    simp only [execute]
    exact .boundary (ih (update s))
  | send q next ih =>
    generalize h : step q s = p
    obtain ⟨r, t⟩ := p
    simp only [execute, h]
    exact .call (one q s r t h) (ih r t)

def Identified (pin : ContractTtl.Hash) (s : Snapshot) (id : Auth.ContractId) : Prop :=
  Dispatch.resolve s.ctx s.state id = .ok (.wasm pin) ∧
  ∃ bytes ttl, s.state.contractTtl (ContractTtl.slot (.code pin)) =
    some ⟨.wasmBytes bytes, ttl⟩ ∧ codeHash bytes = pin

variable (pin : ContractTtl.Hash) (cell : Context → Cell K V)
    (action : Context → A → Invocation.Action Unit)
    (getter : Context → Invocation.Action (Option V))
    (invoke : Context → Dispatch.Target → Bool → State → Option (Except HostError RuntimeVal) × State)

def runStep (q : Request A) (s : Snapshot) : Result V × Snapshot :=
  match q with
  | .external target recover =>
    match invoke s.ctx target recover s.state with
    | (none, _) => (.rejected, s)
    | (some r, t) => (.external r, ⟨s.ctx, t⟩)
  | .write a =>
    if installed s.ctx s.state s.ctx.contractId pin then
      let (r, t) := runTx (action s.ctx a) s.state
      (.write r, ⟨s.ctx, t⟩)
    else (.rejected, s)
  | .query =>
    if installed s.ctx s.state s.ctx.contractId pin then
      let (r, t) := runTx (getter s.ctx) s.state
      (.query r, ⟨s.ctx, t⟩)
    else (.rejected, s)

variable (edit : Context → A → Edit K V)
    (canonical : Dispatch.Target → Prop)

def spec (q : Request A) (s : Snapshot) (r : Result V) (t : Snapshot) : Prop :=
  t.ctx = s.ctx ∧ match q, r with
  | .external target recover, .external result =>
    Identified pin s target.contract ∧ canonical target ∧
    invoke s.ctx target recover s.state = (some result, t.state) ∧
    (s.ctx.contractId ≠ target.contract → t.state.store (cell s.ctx).slot = s.state.store (cell s.ctx).slot)
  | .write a, .write result =>
    Identified pin s s.ctx.contractId ∧ runTx (action s.ctx a) s.state = (result, t.state) ∧
    (cell s.ctx).read t.state = predict (cell s.ctx) (edit s.ctx a) result ((cell s.ctx).read s.state)
  | .query, .query result =>
    Identified pin s s.ctx.contractId ∧ result = (cell s.ctx).read s.state ∧
    t.state.store = s.state.store ∧ t.state.contractTtl = s.state.contractTtl
  | .external target recover, .rejected => t = s ∧ invoke s.ctx target recover s.state = (none, s.state)
  | _, .rejected => t = s ∧ ¬ Identified pin s s.ctx.contractId
  | _, _ => False

theorem verify_installed
    (writes : ∀ ctx a, action ctx a = applyEdit (cell ctx) (edit ctx a))
    (reads : ∀ ctx, getter ctx = (cell ctx).get)
    (accepted : ∀ ctx target recover s r t, invoke ctx target recover s = (some r, t) →
      Identified pin ⟨ctx, s⟩ target.contract ∧ canonical target)
    (rejected : ∀ ctx target recover s t, invoke ctx target recover s = (none, t) → t = s)
    (frame : ∀ ctx target recover s, ctx.contractId ≠ target.contract →
      (invoke ctx target recover s).2.store (cell ctx).slot = s.store (cell ctx).slot)
    (xs : Script A V) (s : Snapshot) :
    let (rs, t) := execute (runStep pin action getter invoke) xs s
    Checked (spec pin cell action invoke edit canonical) s rs t := by
  apply verify
  intro q pre r post h
  cases q with
  | external target recover =>
    cases call : invoke pre.ctx target recover pre.state with
    | mk result u =>
      cases result with
      | none =>
        have same := rejected _ _ _ _ _ call
        subst u
        simp only [runStep, call] at h
        cases h
        exact ⟨rfl, rfl, call⟩
      | some v =>
        simp only [runStep, call] at h
        cases h
        obtain ⟨id, valid⟩ := accepted _ _ _ _ _ _ call
        refine ⟨rfl, id, valid, call, fun ne => ?_⟩
        have equal := frame pre.ctx target recover pre.state ne
        rw [call] at equal
        exact equal
  | write a =>
    simp only [runStep] at h
    split at h
    · rename_i ok
      cases run : runTx (action pre.ctx a) pre.state with
      | mk result t =>
        rw [run] at h
        cases h
        refine ⟨rfl, (installed_iff _ _ _ _).mp ok, run, ?_⟩
        rw [writes] at run
        exact step _ _ run
    · rename_i bad
      cases h
      exact ⟨rfl, rfl, fun identified => bad ((installed_iff _ _ _ _).mpr identified)⟩
  | query =>
    simp only [runStep] at h
    split at h
    · rename_i ok
      rw [reads, runTx, Cell.get_run] at h
      cases result : (cell pre.ctx).read pre.state <;> rw [result] at h <;> cases h <;>
        exact ⟨rfl, (installed_iff _ _ _ _).mp ok, result.symm, rfl, rfl⟩
    · rename_i bad
      cases h
      exact ⟨rfl, rfl, fun identified => bad ((installed_iff _ _ _ _).mpr identified)⟩

theorem preflight_frame (reg : Dispatch.Registry) (ctx : Context) (target : Dispatch.Target)
    (recover : Bool) (s : State)
    (denied : ∃ e, Dispatch.prepare reg ctx s target = .error e) :
    (invokeTx reg ctx target recover s).2.store = s.store := by
  obtain ⟨e, h⟩ := denied
  cases recover <;>
    simp only [invokeTx, Bool.false_eq_true, ite_false, ite_true, runTx, Dispatch.Action.toLedger,
      ExceptT.run, Dispatch.invoke, Dispatch.tryInvoke, h, Dispatch.recover]
  · rfl
  · cases e.recoveryCode <;> rfl

theorem preflight_ready (reg : Dispatch.Registry) (ctx : Context) (target : Dispatch.Target)
    (s : State) (body : Dispatch.Action RuntimeVal)
    (ready : Dispatch.prepare reg ctx s target = .ok body) :
    (∃ repr, SymbolCodec.encode target.function.toUTF8 = .ok repr) ∧
    (target.function.toList.take 2 == ['_', '_']) = false ∧
    checkReentry .prohibited s.activeFrames target.contract = .ok () := by
  cases symbol : SymbolCodec.encode target.function.toUTF8 with
  | error e =>
    simp only [Dispatch.prepare, symbol, Bind.bind, Except.bind] at ready
    cases ready
  | ok repr =>
    refine ⟨⟨repr, rfl⟩, ?_⟩
    cases name : (target.function.toList.take 2 == ['_', '_']) with
    | true =>
      simp only [Dispatch.prepare, symbol, name, ite_true, Bind.bind, Except.bind, throw] at ready
      cases ready
    | false =>
      refine ⟨rfl, ?_⟩
      cases check : checkReentry .prohibited s.activeFrames target.contract with
      | ok => rfl
      | error e =>
        simp only [Dispatch.prepare, symbol, name, Bool.false_eq_true, ite_false, check,
          Bind.bind, Except.bind] at ready
        cases ready

end SorobanLean.SDK.PinnedDispatch.History
#assert_module_standard_axioms
