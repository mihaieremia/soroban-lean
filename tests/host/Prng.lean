import SorobanLean.Host.Prng
namespace PrngTests
open SorobanLean.Host.Prng

-- HMAC-SHA256, rand 0.8.5 and rand_chacha 0.3.1 with the same sequence of calls.
def checkTrace : Bool := Id.run do
  let .ok s := reseed ⟨Array.replicate 32 7⟩ | return false
  let (bytes, s) := bytesNew s 5
  if bytes.data != #[161,244,59,199,41] then return false
  let .ok (some (x, s)) := inclusive s 2 10000000000000000000 64 | return false
  if x != 7890139126225715761 then return false
  let some (xs, s) := shuffle s (List.range 12).toArray 64 | return false
  if xs != #[7,0,10,4,3,5,8,1,9,2,6,11] then return false
  return (bytesNew s 10).1.data == #[159,217,71,243,141,131,161,242,58,232]

#guard checkTrace
example : reseed ByteArray.empty = .error (.hostError 8 9) := rfl
example (s : State) : inclusive s 8 4 20 = .error .invalidValue := rfl
example (s : State) : inclusive s 0 4 0 = .ok none := rfl
end PrngTests

open SorobanLean.Host.Prng

-- Compare both output and stream position against tests/host/prng/main.rs.
def main : IO Unit := do
  for tag in ([0, 1, 7, 42, 127, 128, 254, 255] : List UInt8) do
    let seed := (List.range 32).map fun i => tag + i.toUInt8
    let .ok initial := reseed ⟨seed.toArray⟩ | throw (IO.userError "reseed failed")
    IO.println s!"seed {tag}"
    let mut s := initial
    for len in ([0, 1, 2, 3, 4, 5, 63, 64, 65, 257] : List UInt32) do
      let (bytes, next) := bytesNew s len
      IO.println s!"{next.position} {bytes.data.toList}"
      s := next
    let top : UInt64 := 18446744073709551615
    for (lo, hi) in [(0, top), (top, top), (top - 1, top), (9, 300),
                     (0, 2^63), (2, 10000000000000000000)] do
      let .ok (some (n, next)) := inclusive s lo hi 64 | throw (IO.userError "sampling failed")
      IO.println s!"{next.position} {n}"
      s := next
    for len in [0, 1, 2, 12, 33, 65] do
      let some (xs, next) := shuffle s (List.range len).toArray 64 | throw (IO.userError "shuffle failed")
      IO.println s!"{next.position} {xs.toList}"
      s := next
    let (fresh, parent) := child s
    for frame in [fresh, parent] do
      let (bytes, next) := bytesNew frame 33
      IO.println s!"{next.position} {bytes.data.toList}"

#assert_module_standard_axioms
