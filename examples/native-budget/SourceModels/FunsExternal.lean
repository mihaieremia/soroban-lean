module
public import Aeneas
@[expose] public section

open Aeneas Aeneas.Std

/-- Rust core implements saturating multiplication with checked multiplication
and the maximum value on overflow. -/
@[rust_fun "core::num::{u64}::saturating_mul"]
def core.num.U64.saturating_mul (x y : U64) : Result U64 :=
  .ok ((U64.checked_mul x y).getD 18446744073709551615#u64)
