use soroban_env_host::HostError;
use soroban_wasmi::core::{Trap, TrapCode};

pub fn wrap(error: HostError) -> Trap {
    Trap::from(error)
}

pub fn inspect(trap: &Trap) -> Option<TrapCode> {
    trap.trap_code()
}

pub fn take(trap: Trap) -> Option<HostError> {
    trap.downcast::<HostError>()
}
pub fn into_vm(trap: Trap) -> soroban_wasmi::Error {
    soroban_wasmi::Error::from(trap)
}
