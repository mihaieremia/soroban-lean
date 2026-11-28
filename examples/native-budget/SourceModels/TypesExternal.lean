module
public import Aeneas
@[expose] public section

open Aeneas Aeneas.Std

/-- The contents and signed borrow counter of one live RefCell. -/
@[rust_type "core::cell::RefCell"]
structure core.cell.RefCell (T : Type _) where
  borrowCount : Int
  contents : T

/-- The value isolated by a successful exclusive borrow. -/
@[rust_type "core::cell::RefMut" (mutRegions := #[0])]
structure core.cell.RefMut (T : Type _) where
  contents : T

/-- Rc dereference projects its live referent. -/
@[rust_type "alloc::rc::Rc"]
abbrev alloc.rc.Rc (T : Type _) := T

/-- Acquisition accepts only the unused counter and creates one writer. -/
def core.cell.RefCell.acquireMut {T : Type _} (cell : core.cell.RefCell T) :
    Option (core.cell.RefCell T × core.cell.RefMut T) :=
  if cell.borrowCount = 0 then
    some ({ cell with borrowCount := -1 }, ⟨cell.contents⟩)
  else none

/-- Release writes the guard's contents to the cell and drops one writer.
The budget uses a single guard acquired from an unused cell. -/
def core.cell.RefCell.releaseMut {T : Type _} (cell : core.cell.RefCell T)
    (guard : core.cell.RefMut T) : core.cell.RefCell T :=
  ⟨cell.borrowCount + 1, guard.contents⟩

/-- Retain the error type and code as separate discriminants at the translation
boundary. -/
@[rust_type "soroban_env_common::error::Error"]
abbrev soroban_env_common.error.Error := I32 × I32

/-- The fuel query reads the CPU budget and does not inspect the Wasmi costs
configuration. -/
@[rust_type "soroban_wasmi::engine::config::FuelCosts"]
def soroban_wasmi.engine.config.FuelCosts := Unit

/-- Diagnostic payloads are outside the budget arithmetic projection. -/
def NativeBudget.Code.host.error.DebugInfo := Unit
