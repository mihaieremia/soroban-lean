import SorobanLean.Host.Prng

/-! Protocol 30 host PRNG lifecycle, assuming valid object handles and sufficient budget.
The stack is innermost first. Frame exit discards the local generator even on failure,
while the host's base stream advances independently of storage rollback. -/
namespace SorobanLean.Host.FramePrng

structure Context where
  base : Option Prng.State := none
  frames : List (Option Prng.State) := []

/-- Host::set_base_prng_seed reserves both recording-auth and test streams
even in production builds. Each reservation consumes eight words. -/
def reserve (s : Prng.State) : Prng.State :=
  (Prng.child (Prng.child s).2).2

theorem reserve_position (s : Prng.State) :
    (reserve s).position = s.position + 16 := rfl

def init (seed : ByteArray) : Except HostError Context := do
  let s ← Prng.reseed seed
  return { base := some (reserve s) }

def push (c : Context) : Context := { c with frames := none :: c.frames }

def pop (c : Context) : Option Context :=
  match c.frames with
  | [] => none
  | _ :: rest => some { c with frames := rest }

theorem unused (c : Context) : pop (push c) = some c := rfl

abbrev Result (α : Type) := Except HostError α × Context

/-- Host::with_current_prng installs a fresh stream on first use, including
when the callback returns a host error. An absent result indicates fuel exhaustion. -/
def withCurrent (c : Context) (f : Prng.State → Except HostError (Option (α × Prng.State))) :
    Option (Result α) :=
  let run (s : Prng.State) (base : Option Prng.State) (rest : List (Option Prng.State)) :=
    match f s with
    | .error e => some (.error e, ⟨base, some s :: rest⟩)
    | .ok none => none
    | .ok (some (v, t)) => some (.ok v, ⟨base, some t :: rest⟩)
  match c.frames, c.base with
  | some s :: rest, b => run s b rest
  | none :: rest, some b =>
    let (s, next) := Prng.child b
    run s (some next) rest
  | _, _ => some (.error (.hostError 2 7), c)

def bytesNew (c : Context) (len : UInt32) : Option (Result ByteArray) :=
  withCurrent c fun s => .ok (some (Prng.bytesNew s len))

def reseed (c : Context) (seed : ByteArray) : Option (Result Unit) :=
  match Prng.reseed seed with
  | .error e => some (.error e, c)
  | .ok t => withCurrent c fun _ => .ok (some ((), t))

def inclusive (c : Context) (lo hi : UInt64) (fuel : Nat) : Option (Result UInt64) :=
  withCurrent c fun s => Prng.inclusive s lo hi fuel

def shuffle (c : Context) (xs : Array α) (fuel : Nat) : Option (Result (Array α)) :=
  withCurrent c fun s => .ok (Prng.shuffle s xs fuel)

theorem first_draw (b : Prng.State) (rest : List (Option Prng.State)) (len : UInt32) :
    let r := Prng.bytesNew (Prng.child b).1 len
    bytesNew (push ⟨some b, rest⟩) len =
      some (.ok r.1, ⟨some { b with position := b.position + 8 }, some r.2 :: rest⟩) := rfl

theorem resume (base : Option Prng.State) (s : Prng.State)
    (rest : List (Option Prng.State)) (len : UInt32) :
    let r := Prng.bytesNew s len
    bytesNew ⟨base, some s :: rest⟩ len = some (.ok r.1, ⟨base, some r.2 :: rest⟩) := rfl

theorem invalid_reseed (c : Context) (seed : ByteArray) (h : seed.size ≠ 32) :
    reseed c seed = some (.error (.hostError 8 9), c) := by
  simp [reseed, Prng.reseed, h]

theorem invalid_range_first_use (b : Prng.State) (rest : List (Option Prng.State))
    (lo hi : UInt64) (fuel : Nat) (h : lo > hi) :
    inclusive (push ⟨some b, rest⟩) lo hi fuel =
      some (.error .invalidValue, ⟨some (Prng.child b).2, some (Prng.child b).1 :: rest⟩) := by
  simp [inclusive, withCurrent, push, Prng.inclusive, h]

theorem inclusive_bounds {c d : Context} {lo hi n : UInt64} {fuel : Nat}
    (ok : inclusive c lo hi fuel = some (.ok n, d)) : lo ≤ n ∧ n ≤ hi := by
  unfold inclusive withCurrent at ok
  dsimp only at ok
  split at ok <;> (first | cases ok | split at ok <;> cases ok)
  all_goals apply Prng.inclusive_bounds; assumption

end SorobanLean.Host.FramePrng
#assert_module_standard_axioms
