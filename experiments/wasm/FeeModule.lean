import Fragment

namespace FeeExport

abbrev Bytes := List Nat

-- The launcher checks the digest and runs wasm-tools validation first.
-- Reading bytes is part of the trusted loader, never a proof rule.
open Lean Elab Term in
elab "feeBytes" : term => do
  let some file ← IO.getEnv "SRBL_FEE_WASM" | throwError "use check-export.sh to stage the pinned artifact"
  let bytes ← IO.FS.readBinFile file
  return toExpr (bytes.data.toList.map UInt8.toNat)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

def pinned : Bytes := feeBytes

structure Module where
  entry : Bytes
  helper : Bytes
  guest : Bytes

/-- Only one- and two-byte unsigned LEB section and function sizes are supported. -/
def sized (input : Bytes) : Option (Bytes × Bytes) := do
  let h :: t := input | none
  let (n, rest) ← if h < 128 then some (h, t) else do
    let x :: xs := t | none
    guard (x < 128)
    pure (h - 128 + 128 * x, xs)
  let part := rest.take n
  guard (part.length = n)
  pure (part, rest.drop n)

def sectionOf (id : Nat) (input : Bytes) : Option (Bytes × Bytes) := do
  let kind :: rest := input | none
  guard (kind = id)
  sized rest

def expect (id : Nat) (payload input : Bytes) : Option Bytes := do
  let (found, rest) ← sectionOf id input
  guard (found = payload)
  pure rest

def ascii (s : String) : Bytes := s.toList.map Char.toNat

/-- The remaining custom sections have no execution semantics here. -/
def metadata : Nat → Bytes → Bool
  | _, [] => true
  | 0, _ => false
  | fuel + 1, bytes =>
    match sectionOf 0 bytes with
    | some (_, rest) => metadata fuel rest
    | none => false

/-- Exact supported layout, including code indices, signatures, initial
    global values, one 16-page memory and a zero-length active data segment. -/
def decode (bytes : Bytes) : Option Module := do
  guard (bytes.take 8 = [0,97,115,109,1,0,0,0])
  let rest ← expect 1 [2,0x60,2,0x7e,0x7e,1,0x7e,0x60,3,0x7f,0x7f,0x7f,1,0x7e] (bytes.drop 8)
  let rest ← expect 2 ([1,1] ++ ascii "v" ++ [1] ++ ascii "g" ++ [0,0]) rest
  let rest ← expect 3 [3,0,1,1] rest
  let rest ← expect 4 [1,0x70,1,1,1] rest
  let rest ← expect 5 [1,0,16] rest
  let top := [0x41,0x80,0x80,0xc0,0,0x0b]
  let rest ← expect 6 ([2,0x7f,1] ++ top ++ [0x7f,0] ++ top) rest
  let rest ← expect 7 ([3,6] ++ ascii "memory" ++ [2,0,5] ++ ascii "split" ++ [0,1,1,95,3,1]) rest
  let (code, rest) ← sectionOf 10 rest
  let 3 :: functions := code | none
  let (f, tail) ← sized functions
  let (g, tail) ← sized tail
  let (h, []) ← sized tail | none
  let 1 :: 1 :: 0x7f :: entry := f | none
  let 0 :: helper := g | none
  let 0 :: guest := h | none
  let rest ← expect 11 ([1,0] ++ top ++ [0]) rest
  let rest ← expect 0 ([17] ++ ascii "contractenvmetav0" ++ [0,0,0,0,0,0,0,28,0,0,0,0]) rest
  guard (metadata 16 rest)
  pure {entry, helper, guest}

-- The bodies are slices of the loaded bytes, not handwritten WAT.
def program : Module :=
  ⟨(pinned.drop 0x67).take 127, (pinned.drop 0xe8).take 13, (pinned.drop 0xf7).take 25⟩

theorem decoded : decode pinned = some program := by rfl

theorem arithmetic_bytes : ((program.entry.drop 41).take 49) = FeeWords.body := by rfl

theorem rejects_other_export : decode (pinned.set 0x53 0) = none := by rfl
theorem rejects_other_import : decode (pinned.set 0x1e 104) = none := by rfl

end FeeExport

#assert_module_standard_axioms
