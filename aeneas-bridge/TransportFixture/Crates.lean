import Aeneas

/-! Three "extractions" of one shared function, in the shape Aeneas generates. `crate_a` and
`crate_b` are identical up to the crate name; `crate_c` differs in one constant. -/

open Aeneas Aeneas.Std Result

namespace crate_a
structure Pair where
  lo : Std.U32
  hi : Std.U32

structure Payload where
  amount : Std.U32

def bump (x : Std.U32) : Result Std.U32 := x + 1#u32

def bumpTwice (x : Std.U32) : Result Std.U32 := do
  let y ← bump x
  bump y

def bumpPair (p : Pair) : Result Pair := do
  let lo ← bump p.lo
  ok { p with lo }
end crate_a

namespace crate_b
structure Pair where
  lo : Std.U32
  hi : Std.U32

structure Payload where
  amount : Std.U32

def bump (x : Std.U32) : Result Std.U32 := x + 1#u32

def bumpTwice (x : Std.U32) : Result Std.U32 := do
  let y ← bump x
  bump y

def bumpPair (p : Pair) : Result Pair := do
  let lo ← bump p.lo
  ok { p with lo }
end crate_b

namespace crate_c
structure Pair where
  lo : Std.U32
  hi : Std.U32

-- The negative transport target deliberately differs in this field type.
structure Payload where
  amount : Std.U64

def bump (x : Std.U32) : Result Std.U32 := x + 2#u32

def bumpTwice (x : Std.U32) : Result Std.U32 := do
  let y ← bump x
  bump y

def bumpPair (p : Pair) : Result Pair := do
  let lo ← bump p.lo
  ok { p with lo }
end crate_c
