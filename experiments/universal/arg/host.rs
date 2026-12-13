use soroban_env_host::{CheckedEnvArg, Host, HostError, U32Val};
pub fn validate(host: &Host, v: U32Val) -> Result<U32Val, HostError> {
    v.check_env_arg(host)
}
