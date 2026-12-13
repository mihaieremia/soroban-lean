import BodyBridge

/-!
The callback exposes two trace sites. A hook receives a shared Host with
interior mutation, and either site can return an error. Frame claims below
therefore compare with the state left by the last executed site, including
the early-return cases in which the return hook is skipped.
-/
namespace SorobanUniversal.Sequence.Footprint
open Bridge
variable {S E H B A C F M : Type}

/-- Replace both hook stages only for stating the local frame obligations. -/
def quiet (d : Getter S E H) : Getter S E H :=
  {d with enter := fun _ => stop (.ok ()), traceReturn := fun _ => stop (.ok ())}

def prefixAfterEntry (d : Getter S E H) : Step S E (Except H Bits) :=
  bindStep d.returnFuel fun _ =>
  bindStep d.charge fun _ =>
  bindStep (d.admit ()) d.body

def beforeReturn (d : Getter S E H) : Step S E (Except H Bits) :=
  bindStep (d.enter ()) fun _ => prefixAfterEntry d

def tailAfterHook (d : Getter S E H) (r : Except H Bits) : Step S E Word :=
  bindStep (d.augment r) d.deliver

private theorem assoc (x : Step S E A) (f : A → Step S E B) (g : B → Step S E C) :
    bindStep (bindStep x f) g = bindStep x (fun a => bindStep (f a) g) := by
  funext s
  unfold bindStep
  cases x s with
  | mk r t => cases r <;> rfl

theorem factor (d : Getter S E H) :
    d.invoke () = release d.cleanup
      (bindStep (beforeReturn d) fun r =>
        bindStep (d.traceReturn r) fun _ => tailAfterHook d r) := by
  simp only [Phases.invoke, beforeReturn, prefixAfterEntry, tailAfterHook, assoc]

theorem entryFrame (observe : S → B) (d : Getter S E H)
    (h : FrameDuties observe (quiet d)) (s : S) :
    observe (beforeReturn d s).2 = observe (d.enter () s).2 := by
  have rest : Preserves observe (prefixAfterEntry d) :=
    h.returnFuel.bind fun _ => h.charge.bind fun _ => (h.admit ()).bind h.body
  unfold beforeReturn bindStep
  cases d.enter () s with
  | mk r t =>
    cases r with
    | error => rfl
    | ok => exact rest t

theorem tailFrame (observe : S → B) (d : Getter S E H)
    (h : FrameDuties observe (quiet d)) (r : Except H Bits) :
    Preserves observe (tailAfterHook d r) := by
  have settle (p : Except E Word) : Preserves observe (d.settle p) :=
    h.accessCaller.bind fun _ => h.refill.bind fun _ => Preserves.stop observe p
  apply (h.augment r).bind
  intro out
  cases out with
  | error e => exact (h.escalate e).bind fun t => settle (.error t)
  | ok n => exact (h.checkReturn n).bind fun _ => (h.marshal n).bind settle

/-- Exact location of the last potentially frame-changing callback. The
    entry stage is always considered. A pending host error is a successful
    prefix and is therefore visible to the second hook. -/
def visible (d : Getter S E H) (s : S) : S :=
  match beforeReturn d s with
  | (.error _, _) => (d.enter () s).2
  | (.ok r, t) => (d.traceReturn r t).2

theorem lastHook (observe : S → B) (d : Getter S E H)
    (h : FrameDuties observe (quiet d)) (s : S) :
    observe (d.invoke () s).2 = observe (visible d s) := by
  have before := entryFrame observe d h s
  rw [factor]
  unfold release
  simp only [show ∀ r t, observe (d.cleanup r t) = observe t from h.cleanup]
  unfold visible bindStep
  cases hp : beforeReturn d s with
  | mk r t =>
    rw [hp] at before
    cases r with
    | error => exact before
    | ok r =>
      simp only
      cases d.traceReturn r t with
      | mk res u =>
        cases res with
        | error => rfl
        | ok => exact tailFrame observe d h r u

/-- Lifting a frame proof to any individual observation, including a
dependent field selected before calling the theorem. -/
theorem subfield {obs : S → B} {d : Getter S E H}
    (h : FrameDuties obs d) (f : B → C) : FrameDuties (fun s => f (obs s)) d :=
  ⟨fun a s => congrArg f (h.enter a s), fun s => congrArg f (h.returnFuel s),
   fun s => congrArg f (h.charge s), fun a s => congrArg f (h.admit a s),
   fun a s => congrArg f (h.body a s), fun r s => congrArg f (h.traceReturn r s),
   fun r s => congrArg f (h.augment r s), fun r s => congrArg f (h.checkReturn r s),
   fun r s => congrArg f (h.marshal r s), fun e s => congrArg f (h.escalate e s),
   fun s => congrArg f (h.accessCaller s), fun s => congrArg f (h.refill s),
   fun r s => congrArg f (h.cleanup r s)⟩

/-- F contains every protected field other than the ledger and its counter.
M is the writable projection, including metering and diagnostic effects. -/
abbrev Host (F M : Type) := State (F × M)

def snapshot (s : Host F M) : State F := project Prod.fst s

def patch (s : Host F M) (m : M) : Host F M := {s with rest := (s.rest.1, m)}

abbrev Update (F M E A : Type) := Host F M → Except E A × M

def applyUpdate (x : Update F M E A) : Step (Host F M) E A :=
  fun s => ((x s).1, patch s (x s).2)

abbrev Diagnostic (F M H : Type) :=
  LedgerBorrow.Callback srbl_host30.soroban_env_host.ledger_info.LedgerInfo →
  Host F M → H × M

def report (x : Diagnostic F M H) : Report (F × M) H :=
  fun event s => ((x event s).1, s.rest.1, (x event s).2)

/-- Only trace stages may replace an entire host state. The remaining
adapters may read the entire state and return different effects on failure.
They must be justified independently for a production certificate. -/
structure Actions (F M E H : Type) where
  enter : Step (Host F M) E Unit
  traceReturn : Except H Bits → Step (Host F M) E Unit
  returnFuel : Update F M E Unit
  charge : Update F M E Unit
  diagnostic : Diagnostic F M H
  escalate : H → Update F M E E
  accessCaller : Update F M E Unit
  refill : Update F M E Unit
  cleanup : Except E Word → Host F M → M

def model (a : Actions F M E H) : Context (Host F M) E H where
  ledger := fun s => s.ledger.map info
  borrow := borrow (report a.diagnostic)
  internal := missing (report a.diagnostic)
  enter := a.enter
  returnFuel := applyUpdate a.returnFuel
  charge := applyUpdate a.charge
  traceReturn := a.traceReturn
  augmentError := fun e s => (e, s)
  checkReturn := fun _ => stop (.ok ())
  escalate := fun err => applyUpdate (a.escalate err)
  accessCaller := applyUpdate a.accessCaller
  refill := applyUpdate a.refill
  cleanup := fun r s => patch s (a.cleanup r s)

theorem bodyFrame (a : Actions F M E H) :
    Preserves snapshot (model a).body := by
  change Preserves snapshot (context (report a.diagnostic) (model a)).body
  rw [← phase_eq]
  intro s
  unfold phase Bridge.read
  rw [LedgerBorrow.refinement]
  cases s with
  | mk flag ledger rest =>
    by_cases ok : LedgerBorrow.available flag <;> cases ledger <;>
      simp [ok, snapshot, project, report]

theorem localFrame (a : Actions F M E H) :
    FrameDuties snapshot (quiet (model a).phases) :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
   fun _ => bodyFrame a, fun _ _ => rfl, by intro r s; cases r <;> rfl,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
   fun _ _ => rfl⟩

/-- No hook noninterference premise is needed for this equality. -/
theorem moduloHooks (a : Actions F M E H) (s : Host F M) :
    snapshot ((model a).phases.invoke () s).2 = snapshot (visible (model a).phases s) :=
  lastHook snapshot _ (localFrame a) s

/-- Individual projections can be fixed even if the hooks change other
fields. For instance, preserving storage need not imply preserving the
ledger seen at body entry. -/
theorem stableField (a : Actions F M E H) (f : State F → B)
    (enter : Preserves (fun s => f (snapshot s)) a.enter)
    (ret : ∀ r, Preserves (fun s => f (snapshot s)) (a.traceReturn r)) :
    FrameDuties (fun s => f (snapshot s)) (model a).phases := by
  have q := subfield (localFrame a) f
  exact ⟨fun _ => enter, q.returnFuel, q.charge, q.admit, q.body, ret,
    q.augment, q.checkReturn, q.marshal, q.escalate, q.accessCaller, q.refill, q.cleanup⟩

end SorobanUniversal.Sequence.Footprint
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Footprint.factor
#emit_soroban_theorem_type SorobanUniversal.Sequence.Footprint.entryFrame
#emit_soroban_theorem_type SorobanUniversal.Sequence.Footprint.tailFrame
#emit_soroban_theorem_type SorobanUniversal.Sequence.Footprint.lastHook
#emit_soroban_theorem_type SorobanUniversal.Sequence.Footprint.bodyFrame
#emit_soroban_theorem_type SorobanUniversal.Sequence.Footprint.localFrame
#emit_soroban_theorem_type SorobanUniversal.Sequence.Footprint.moduloHooks
#emit_soroban_theorem_type SorobanUniversal.Sequence.Footprint.stableField
