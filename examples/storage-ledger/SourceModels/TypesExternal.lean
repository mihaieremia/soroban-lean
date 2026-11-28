import Aeneas
import SorobanLean.Host.GuestStorage

open Aeneas

/-- Storage context and starting ledger for the pure source specialization. -/
@[rust_type "soroban_sdk::env::Env"]
structure soroban_sdk.env.Env where
  context : SorobanLean.Host.GuestStorage.Ctx
  initialStore : SorobanLean.Host.GuestStorage.Store
