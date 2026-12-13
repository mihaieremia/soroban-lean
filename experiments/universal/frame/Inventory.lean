import FrameProof
import HostLayout

namespace SorobanUniversal.Sequence.Footprint
open Bridge

/-- Each column may have its own Lean representation. The ledger contents
    and its counter are separate, typed components of LedgerBorrow.Frame.
    The extra columns include VM and rollback state outside HostImpl. -/
inductive FixedKey where
  | moduleCache | sourceAccount | objects | storage | contextStack
  | authorization | diagnosticLevel | basePrng | storageKeyConversion | traceHook
  | outstandingBorrows | rollback | callerData
  deriving DecidableEq

inductive WriteKey where
  | budget | events | disableTracing | vmFuel
  deriving DecidableEq

inductive Role where
  | ledger
  | stable (key : FixedKey)
  | writable (key : WriteKey)
  deriving DecidableEq

def layout : List (String × Role) :=
  [("module_cache", .stable .moduleCache), ("source_account", .stable .sourceAccount),
   ("ledger", .ledger), ("objects", .stable .objects), ("storage", .stable .storage),
   ("context_stack", .stable .contextStack), ("budget", .writable .budget),
   ("events", .writable .events), ("authorization_manager", .stable .authorization),
   ("diagnostic_level", .stable .diagnosticLevel), ("base_prng", .stable .basePrng),
   ("storage_key_conversion_active", .stable .storageKeyConversion),
   ("trace_hook", .stable .traceHook), ("disable_tracing", .writable .disableTracing)]

/-- Check the complete default-feature HostImpl field inventory. This pins
the proposed partition; it does not prove that native code respects it. -/
theorem layout_complete :
    layout.map Prod.fst = hostFields ∧ (layout.map Prod.snd).Nodup := by decide

abbrev Columns {K : Type} (V : K → Type) := (k : K) → V k

variable {V : FixedKey → Type} {W : WriteKey → Type} {E H : Type}

/-- Explicit component identities even if either trace callback fails.
    Guard flags are restored relative to the last externally visible state. -/
theorem fields (a : Actions (Columns V) (Columns W) E H) (s : Host (Columns V) (Columns W)) :
    let post := ((model a).phases.invoke () s).2
    let seen := visible (model a).phases s
    post.ledger = seen.ledger ∧ post.flag = seen.flag ∧
    ∀ k, post.rest.1 k = seen.rest.1 k := by
  have eq := moduloHooks a s
  exact ⟨congrArg (fun x : State (Columns V) => x.ledger) eq, congrArg (fun x : State (Columns V) => x.flag) eq,
    fun k => congrArg (fun x : State (Columns V) => x.rest k) eq⟩

/-- Recover absolute preservation only if the two hook stages preserve
the projection, regardless of the result, metering or cleanup outcome. -/
theorem stable (a : Actions (Columns V) (Columns W) E H)
    (enter : Preserves snapshot a.enter)
    (ret : ∀ r, Preserves snapshot (a.traceReturn r))
    (s : Host (Columns V) (Columns W)) :
    let post := ((model a).phases.invoke () s).2
    post.ledger = s.ledger ∧ post.flag = s.flag ∧ ∀ k, post.rest.1 k = s.rest.1 k := by
  have eq := (stableField a id enter ret).invoke () s
  exact ⟨congrArg (fun x : State (Columns V) => x.ledger) eq, congrArg (fun x : State (Columns V) => x.flag) eq,
    fun k => congrArg (fun x : State (Columns V) => x.rest k) eq⟩

end SorobanUniversal.Sequence.Footprint
#assert_module_standard_axioms
#emit_soroban_theorem_type SorobanUniversal.Sequence.Footprint.layout_complete
#emit_soroban_theorem_type SorobanUniversal.Sequence.Footprint.fields
#emit_soroban_theorem_type SorobanUniversal.Sequence.Footprint.stable
