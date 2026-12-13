import EndpointScan.Types

open Aeneas Aeneas.Std

-- The only opaque Rust primitive in the extracted cost computation.
def core.num.U64.saturating_mul (x y : Std.U64) : Result Std.U64 :=
  .ok ⟨BitVec.ofNat 64 (min (x.val * y.val) (2^64 - 1))⟩
