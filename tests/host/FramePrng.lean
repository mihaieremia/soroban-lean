import SorobanLean.Host.FramePrng

namespace FramePrngTests
open SorobanLean.Host.FramePrng

-- Rust HMAC-SHA256 and rand_chacha 0.3.1, skipping the initial 64 bytes.
-- The first, second and third contract streams draw from separate raw seeds.
def nested : Bool := Id.run do
  let .ok root := init ⟨Array.replicate 32 0⟩ | return false
  let some root := pop (push root) | return false
  let some (.ok a, parent) := bytesNew (push root) 16 | return false
  if a.data != #[82,78,226,155,156,113,7,94,210,231,31,49,14,38,158,29] then return false
  let some (.error .invalidValue, child) := inclusive (push parent) 2 1 32 | return false
  let some (.ok b, child) := bytesNew child 16 | return false
  if b.data != #[58,53,9,51,225,186,130,234,56,240,132,215,17,131,118,27] then return false
  let some parent := pop child | return false
  let some (.ok c, parent) := bytesNew parent 16 | return false
  if c.data != #[119,169,67,74,0,33,229,5,124,88,142,155,100,252,88,124] then return false
  let some root := pop parent | return false
  let some (.ok d, _) := bytesNew (push root) 16 | return false
  return d.data == #[41,51,4,80,188,211,27,26,12,85,244,247,198,64,235,11]

def replaced : Bool := Id.run do
  let .ok root := init ⟨Array.replicate 32 0⟩ | return false
  let some (.ok (), frame) := reseed (push root) ⟨Array.replicate 32 7⟩ | return false
  let some (.ok a, frame) := bytesNew frame 5 | return false
  if a.data != #[161,244,59,199,41] then return false
  let some (.ok x, frame) := inclusive frame 2 10000000000000000000 64 | return false
  if x != 7890139126225715761 then return false
  let some (.ok xs, frame) := shuffle frame (List.range 12).toArray 64 | return false
  return xs == #[7,0,10,4,3,5,8,1,9,2,6,11] && frame.base.map (·.position) == some 24

#guard nested
#guard replaced
example : bytesNew {} 1 = some (.error (.hostError 2 7), {}) := rfl
example : bytesNew (push {}) 1 = some (.error (.hostError 2 7), push {}) := rfl
example : reseed (push {}) ByteArray.empty = some (.error (.hostError 8 9), push {}) := rfl
example (b : SorobanLean.Host.Prng.State) :
    inclusive (push { base := some b }) 0 1 0 = none := rfl
end FramePrngTests
#assert_module_standard_axioms
