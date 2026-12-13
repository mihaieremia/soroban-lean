use soroban_env_host::{EnvBase, Host, HostError};
use std::fmt::Debug;

pub fn trace_call(host: &Host, name: &'static str, args: &[&dyn Debug]) -> Result<(), HostError> {
    host.trace_env_call(name, args)
}

pub fn trace_return(host: &Host, name: &'static str, result: &Result<&dyn Debug, &HostError>) -> Result<(), HostError> {
    host.trace_env_ret(name, result)
}
