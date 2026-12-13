import SorobanLean.ProofAudit

namespace TrapTransport

/- K indexes the distinct concrete Rust types. A dynamic box retains its
concrete type and an owned value. No claim is made about allocator behavior. -/
variable {K : Type} {P : K → Type} [DecidableEq K]

inductive Reason (P : K → Type) where
  | instruction (code : Nat)
  | exit (status : Int)
  | message (s : String)
  | host (value : Sigma P)

inductive Tagged (P : K → Type) where
  | wasm (trap : Reason P)
  | host (func : Nat) (trap : Reason P)

def reason : Tagged P → Reason P
  | .wasm t | .host _ t => t

def code : Reason P → Option Nat
  | .instruction c => some c
  | _ => none

def intoHost : Reason P → Option (Sigma P)
  | .host x => some x
  | _ => none

/-- The inner Box<dyn Any> check. A successful equality test transports
the *entire* value along the type identity. -/
def unbox (want : K) (box : Sigma P) : Option (P want) :=
  if h : box.fst = want then some (h ▸ box.snd) else none

/-- Keep a failed unwrap separate from ordinary type mismatch. -/
inductive Recovery (α : Type) where
  | panic
  | mismatch
  | found (payload : α)

def downcast (want : K) (box : Sigma P) : Recovery (P want) :=
  if box.fst = want then
    match unbox want box with
    | none => .panic
    | some v => .found v
  else .mismatch

def take (want : K) (trap : Reason P) : Recovery (P want) :=
  match intoHost trap with
  | none => .mismatch
  | some box => downcast want box

inductive Op where
  | boxPayload | erase | hostReason | boxReason | tag | untag | vmError
  | probeInstruction | intoHost | asAny | checkIdentity | intoAny | checkBox | unwrap | moveOut
  deriving DecidableEq

inductive Field where
  | symbol | code
  deriving DecidableEq

/-- Untagging consumes the same trap in both engine paths. -/
def route (frame : Option Nat) (e : Sigma P) : Tagged P :=
  match frame with
  | none => .wasm (.host e)
  | some f => .host f (.host e)

abbrev Word := BitVec 64

/-- The caller first borrows the store and returns fuel. A failed operation
already carries its converted HostError and remaining caller state. -/
abbrev Gate (H S : Type) := S → Option H × S

structure Caller (H S : Type) where
  borrow : Gate H S
  returnFuel : Gate H S
  log : String → List Word → S → S
  errorWord : H → Word

inductive Exit (H : Type) where
  | error (payload : H)
  | instruction (code : Nat)
  | failedPropagation
  | panic

def observe {S : Type} (want : K) (c : Caller (P want) S) (msg : String)
    (fields : List Field) (symbol : Word) (trap : Reason P) (s : S) : Exit (P want) × S :=
  match code trap with
  | some n => (.instruction n, s)
  | none =>
    match take want trap with
    | .panic => (.panic, s)
    | .mismatch => (.failedPropagation, s)
    | .found e =>
      let args := fields.map fun field =>
        match field with
        | .symbol => symbol
        | .code => c.errorWord e
      (.error e, c.log msg args s)

def finish {S : Type} (want : K) (c : Caller (P want) S) (msg : String)
    (fields : List Field) (symbol : Word) (trap : Reason P) (s : S) : Exit (P want) × S :=
  match c.borrow s with
  | (some e, u) => (.error e, u)
  | (none, u) =>
    match c.returnFuel u with
    | (some e, v) => (.error e, v)
    | (none, v) => observe want c msg fields symbol trap v


/-- Typed states of the host-error path. Unexpected order gives none,
distinct from a successful probe, a mismatched type and a panic. -/
inductive State (P : K → Type) (want : K) where
  | input (x : Sigma P)
  | boxed (x : Sigma P)
  | erased (x : Sigma P)
  | reason (x : Reason P)
  | trap (x : Reason P)
  | tagged (x : Tagged P)
  | untagged (x : Reason P)
  | vmError (x : Reason P)
  | unclassified (x : Reason P)
  | dynamic (x : Sigma P)
  | borrowed (x : Sigma P)
  | checked (x : Sigma P)
  | anyBox (x : Sigma P)
  | tested (x : Option (P want))
  | recovered (x : P want)
  | done (x : Recovery (P want))

def step {want : K} (frame : Option Nat) : State P want → Op → Option (State P want)
  | .input x, .boxPayload => some (.boxed x)
  | .boxed x, .erase => some (.erased x)
  | .erased x, .hostReason => some (.reason (.host x))
  | .reason x, .boxReason => some (.trap x)
  | .trap x, .tag => some (.tagged (match frame with | none => .wasm x | some f => .host f x))
  | .tagged t, .untag => some (.untagged (reason t))
  | .untagged x, .vmError => some (.vmError x)
  | .vmError x, .probeInstruction =>
    if (code x).isNone then some (.unclassified x) else none
  | .unclassified x, .intoHost => (intoHost x).map State.dynamic
  | .dynamic x, .asAny => some (.borrowed x)
  | .borrowed x, .checkIdentity =>
    if x.fst = want then some (.checked x) else some (.done .mismatch)
  | .checked x, .intoAny => some (.anyBox x)
  | .anyBox x, .checkBox => some (.tested (unbox want x))
  | .tested none, .unwrap => some (.done .panic)
  | .tested (some x), .unwrap => some (.recovered x)
  | .recovered x, .moveOut => some (.done (.found x))
  | .done x, _ => some (.done x)
  | _, _ => none

def execute {want : K} (frame : Option Nat) : List Op → State P want → Option (State P want)
  | [], s => some s
  | op :: ops, s => (step frame s op).bind (execute frame ops)

end TrapTransport
#assert_module_standard_axioms
