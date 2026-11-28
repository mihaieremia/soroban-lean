module
public import Aeneas
@[expose] public section

open Aeneas Aeneas.Std

/-- The fuel query succeeds at index zero. Keep the error type and code as
separate discriminants at the translation boundary. -/
@[rust_type "soroban_env_common::error::Error"]
def soroban_env_common.error.Error := I32 × I32

/-- The fuel query reads the CPU budget and does not inspect the Wasmi costs
configuration. -/
@[rust_type "soroban_wasmi::engine::config::FuelCosts"]
def soroban_wasmi.engine.config.FuelCosts := Unit

/-- Diagnostic payloads are outside the budget arithmetic projection. -/
def NativeBudget.Code.host.error.DebugInfo := Unit
