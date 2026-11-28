module
public import Aeneas
@[expose] public section

open Aeneas

/-- The translated evaluator only constructs successful Rust results, so the
error payload is represented by an empty type at this boundary. -/
@[rust_type "soroban_env_host::host::error::HostError"]
inductive NativeBudget.Code.host.error.HostError
