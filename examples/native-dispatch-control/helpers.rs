
#[allow(dead_code)]
mod ledger_proof {
use super::*;

fn clone_dispatch_host(caller: &wasmi::Caller<Host>) -> Host {
    caller.data().clone()
}

fn settle_dispatch_fuel(caller: &mut wasmi::Caller<Host>, host: &Host) -> Result<(), Trap> {
    FuelRefillable::return_fuel_to_host(caller, host).map_err(Trap::from)
}

// The caller and the cloned host share the budget. Keep a mutable caller
// borrow here so the extraction can return the projected budget receipt.
fn charge_dispatch_host(_caller: &mut wasmi::Caller<Host>, host: &Host) -> Result<(), Trap> {
    Ok(host.charge_budget(ContractCostType::DispatchHostFunction, None)?)
}

fn augment_dispatch_result(host: &Host, result: Result<U32Val, HostError>) -> Result<U32Val, HostError> {
    host.augment_err_result(result)
}

fn validate_dispatch_result(value: U32Val, host: &Host) -> Result<U32Val, Trap> {
    Ok(value.check_env_arg(host)?)
}

fn marshal_dispatch_result(value: U32Val, host: &Host) -> Result<Value, Trap> {
    value.marshal_relative_from_self(host)
}

fn bad_dispatch_signature() -> Trap {
    BadSignature.into()
}

fn escalate_dispatch_error(host: &Host, error: HostError, message: &'static str) -> Trap {
    host.error(error.error, message, &[]).into()
}
