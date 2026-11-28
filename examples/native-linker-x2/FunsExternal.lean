module
public import NativeLinkerX2.Code.Types
@[expose] public section

open Aeneas.Std

/-- Rust's str byte view is the same UTF-8 slice as the Lean str encoding. -/
@[rust_fun "core::str::{str}::as_bytes"]
def core.str.Str.as_bytes (text : Str) : Result (Slice U8) := .ok text
