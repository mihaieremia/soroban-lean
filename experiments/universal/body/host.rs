use soroban_env_host::{Host, VmCaller, VmCallerEnv, U32Val, HostError};

pub fn getter(host: &Host, caller: &mut VmCaller<Host>) -> Result<U32Val, HostError> {
    VmCallerEnv::get_ledger_sequence(host, caller)
}
