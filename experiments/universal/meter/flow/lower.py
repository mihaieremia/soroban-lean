"""Rebind emitted fuel defaults to the existing extracted budget types."""
HEADER = """import Adapters
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.unusedVariables false
set_option linter.style.longLine false
noncomputable section
namespace srbl_host30

"""


def lower(source):
    if "sorry" in source:
        raise ValueError("partial translation")
    parts = []
    for name in ("host.Host.Insts.Soroban_env_hostBudgetAsBudget.as_budget",
                 "budget.Budget.bulk_charge", "budget.Budget.charge",
                 "budget.Budget.get_wasmi_fuel_remaining"):
        start = source.index("def soroban_env_host." + name + "\n")
        parts.append(source[start:source.index("\n\n", start)])
    trait = source.index("/-- Trait declaration: [soroban_env_host::vm::fuel_refillable::FuelRefillable]")
    parts.append(source[trait:])
    text = HEADER + "\n\n".join(parts)
    for count, old, new in [
        (3, "alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref alloc.alloc.Global self", "FlowAccess.deref self"),
        (3, "core.cell.RefCell.Insts.Soroban_env_hostHostErrorTryBorrowOrErr.try_borrow_mut_or_err",
         "FlowAccess.borrow"),
        (3, "let (cf, _) ← core.result.Result.Insts.CoreOpsTry.branch r",
         "let cf ← core.result.Result.Insts.CoreOpsTry.branch r"),
        (2, "core.cell.RefMut.Insts.CoreOpsDerefDerefMut.deref_mut", "FlowAccess.write"),
        (1, "core.cell.RefMut.Insts.CoreOpsDerefDeref.deref", "FlowAccess.read"),
    ]:
        if text.count(old) != count:
            raise ValueError(f"unexpected call sites for {old}")
        text = text.replace(old, new)
    if "axiom " in text or "sorry" in text:
        raise ValueError("unresolved dependency")
    return text
