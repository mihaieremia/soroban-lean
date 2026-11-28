module
public import Aeneas
@[expose] public section

open Aeneas.Std

namespace NativeFuelSettlement.Code

/-- An abstract host error carried unchanged through settlement. -/
structure host.error.HostError where
  code : Nat

/-- The boundary exposes the results of the two budget operations used by the
translated fuel trait. The cost type is its XDR discriminant. -/
structure budget.Budget where
  charge : I32 → U64 → Option U64 → Result (core.result.Result Unit host.error.HostError)
  available : Result (core.result.Result U64 host.error.HostError)

abbrev host.Host := budget.Budget

end NativeFuelSettlement.Code

@[rust_type "soroban_env_common::val::Val"]
abbrev soroban_env_common.val.Val := U64
