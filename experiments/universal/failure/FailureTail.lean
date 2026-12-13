import FailureFacts

namespace Failure

/-- Normal LLBC edges after the callback has made an escalation trap.
A pending trap is returned only if the caller and fuel checks both succeed. -/
inductive Tail where
  | caller (pass fail : Tail)
  | refill (pass fail : Tail)
  | pending
  | residual

variable {S E : Type}

/-- Failed operations can leave a changed state, including charges. E denotes
the exact post-conversion trap, not just its error category. -/
abbrev Attempt (S E : Type) := S → Option E × S

def Tail.run (caller refill : Attempt S E) (pending : E) (s : S) : Tail → Option E × S
  | .pending => (some pending, s)
  | .residual => (none, s)
  | .caller pass fail =>
    match caller s with
    | (none, t) => pass.run caller refill pending t
    | (some e, t) => resume t e fail
  | .refill pass fail =>
    match refill s with
    | (none, t) => pass.run caller refill pending t
    | (some e, t) => resume t e fail
where
  resume (s : S) (e : E) (arm : Tail) :
      Option E × S :=
    match arm with
    | .residual => (some e, s)
    | _ => (none, s)

end Failure
#assert_module_standard_axioms
