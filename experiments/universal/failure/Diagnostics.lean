import FailureFacts

namespace Failure.Diagnostic
open Aeneas Aeneas.Std srbl_failure soroban_env_host.host.error

inductive Stage where
  | symbol | contract | topics | bytes | string | arguments | allocation | charge
  deriving DecidableEq, BEq

/-- This projection tracks the ordered potentially failing calls and the one
explicit push. Subsidiary effects and additional diagnostics from dependencies
belong to S. In particular S may keep charged shadow resources on failure. -/
structure Ops (S : Type) where
  debug : S → Bool × S
  restore : S → S
  borrowEvents : S → Bool × S
  releaseEvents : S → S
  stage : Stage → S → Bool × S

variable {S H D : Type}

def steps (ops : Ops S) : List Stage → S → Bool × S
  | [], s => (true, s)
  | step :: rest, s =>
    match ops.stage step s with
    | (false, t) => (false, t)
    | (true, t) => steps ops rest t

/-- The state returned by the debug gate includes the effects of attempting
to enter shadow mode. On a skipped call the gate includes any cleanup.
On entry restore includes the effects of leaving shadow mode. -/
def debug (ops : Ops S) (body : S → Bool × S) (s : S) : Bool × S :=
  match ops.debug s with
  | (false, t) => (false, t)
  | (true, t) =>
    let (emitted, u) := body t
    (emitted, ops.restore u)

def record (ops : Ops S) (build push : List Stage) (s : S) : Bool × S :=
  debug ops (fun t =>
    match steps ops build t with
    | (false, u) => (false, u)
    | (true, u) => debug ops (steps ops push) u) s

def attempt (ops : Ops S) (build push : List Stage) (s : S) : Bool × S :=
  match ops.borrowEvents s with
  | (false, t) => (false, t)
  | (true, t) =>
    let (emitted, u) := record ops build push t
    (emitted, ops.releaseEvents u)

/-- Branch on whether the outer closure ran. On either path the HostError
uses the original error payload. No assumption of diagnostic success. -/
def run (ops : Ops S) (build push : List Stage) (host : H) (code : U64) (s : S) :
    Result (HostError D × Bool × S) := do
  let base ← make_error (D := D) code
  match ops.debug s with
  | (false, t) => Result.ok (base, false, t)
  | (true, t) =>
    let (emitted, u) := attempt ops build push t
    let info ← Host.maybe_get_debug_info (D := D) host
    Result.ok (⟨code, info⟩, emitted, ops.restore u)

end Failure.Diagnostic
#assert_module_standard_axioms
