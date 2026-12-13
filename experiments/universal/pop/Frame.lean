import Journal

namespace Failure.Pop
open Journal

structure Layout where
  Map : Type
  Event : Type
  Snapshot : Type
  Trackers : Type
  Context : Type
  Rest : Type
  Value : Type
  Error : Type

variable {L : Layout}

structure Point (L : Layout) where
  storage : L.Map
  mark : Nat
  auth : L.Snapshot

structure State (L : Layout) where
  stack : List (L.Context × Nat)
  storage : L.Map
  events : List (L.Event × Bool)
  trackers : L.Trackers
  authDepth : Nat
  net : Nat
  peak : Nat
  rest : L.Rest

inductive Gate
  | context | storage | events | manager | restore | callStack | accounts | invokers
  | refund | depth
  deriving DecidableEq

inductive Fault
  | unmatched | mismatch

abbrev Exit (L : Layout) := Except L.Error L.Value
abbrev Failed (L : Layout) := L.Error × State L

structure Ops (L : Layout) where
  fail : Gate → State L → Option (Failed L)
  error : Fault → State L → Failed L
  restore : L.Snapshot → L.Trackers → L.Trackers
  accounts : L.Trackers → L.Trackers
  invokers : L.Trackers → L.Trackers

def reject (f : Failed L) : Exit L × State L := (.error f.1, f.2)

def guardAt (o : Ops L) (g : Gate) (s : State L) (k : Unit → Exit L × State L) :=
  match o.fail g s with
  | some fault => reject fault
  | none => k ()

inductive Op
  | context | storage | events | manager | restore | trackers | matched | refund | depth

abbrev K (L : Layout) := State L → Exit L × State L

def track (o : Ops L) (s : State L) : State L :=
  if s.authDepth = 0 then s else
  {s with authDepth := s.authDepth - 1, trackers := o.invokers (o.accounts s.trackers)}

def authorize (o : Ops L) (k : K L) (s : State L) :=
  guardAt o .callStack s fun _ =>
    if s.authDepth = 0 then k s else
    let a := {s with authDepth := s.authDepth - 1}
    guardAt o .accounts a fun _ =>
      let b := {a with trackers := o.accounts a.trackers}
      guardAt o .invokers b fun _ =>
        k {b with trackers := o.invokers b.trackers}

/-- The popped context is captured independently of the remaining stack. -/
def interpret (o : Ops L) (rp : Point L) (ctx : Option (L.Context × Nat))
    (depth : Nat) (op : Op) (k : K L) (s : State L) : Exit L × State L :=
  match op with
  | .context => guardAt o .context s fun _ => k {s with stack := s.stack.tail}
  | .storage => guardAt o .storage s fun _ => k {s with storage := rp.storage}
  | .events => guardAt o .events s fun _ => k {s with events := rollback rp.mark s.events}
  | .manager => guardAt o .manager s fun _ => k s
  | .restore => guardAt o .restore s fun _ => k {s with trackers := o.restore rp.auth s.trackers}
  | .trackers => authorize o k s
  | .matched => if ctx.isSome then k s else reject (o.error .unmatched s)
  | .refund =>
    let amount := (ctx.map Prod.snd).getD 0
    if amount = 0 then k s else
    guardAt o .refund s fun _ => k {s with net := s.net - amount}
  | .depth => guardAt o .depth s fun _ =>
      if depth = s.stack.length then k s else reject (o.error .mismatch s)

def execute (o : Ops L) (rp : Point L) (depth : Nat) (res : Exit L)
    (code : List Op) (s : State L) :=
  code.foldr (interpret o rp s.stack.head? depth) (fun u => (res, u)) s

structure Outer (L : Layout) where
  normalize : L.Value → State L → Exit L × State L
  persist : State L → Except L.Error Bool × State L
  reload : State L → Except L.Error Unit × State L
  beforePop : Exit L → State L → Except L.Error Unit × State L

def flush (a : Outer L) (res : Exit L) (s : State L) : Exit L × State L :=
  match res with
  | .error e => (.error e, s)
  | .ok v =>
    match a.persist s with
    | (.error e, t) => (.error e, t)
    | (.ok false, t) => (.ok v, t)
    | (.ok true, t) =>
      match a.reload t with
      | (.error e, u) => (.error e, u)
      | (.ok (), u) => (.ok v, u)

/-- Starts after invocation including its own cleanup. A trap is already
converted to the enclosing function's HostError at this boundary. -/
def prepare (a : Outer L) (completed : Exit L × State L) :=
  let normalized : Exit L × State L := match completed.1 with
    | .error e => (.error e, completed.2)
    | .ok v => a.normalize v completed.2
  flush a normalized.1 normalized.2

end Failure.Pop
#assert_module_standard_axioms
