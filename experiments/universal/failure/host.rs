use soroban_env_host::{Error, HostError, EnvBase, Host, xdr::{ScErrorCode, ScErrorType}};

pub fn context_internal() -> u64 {
    Error::from_type_and_code(ScErrorType::Context, ScErrorCode::InternalError).to_val().get_payload()
}
pub fn augment<T>(host: &Host, result: Result<T, HostError>) -> Result<T, HostError> {
    host.augment_err_result(result)
}
pub fn make_error(e: Error) -> HostError {
    HostError::from(e)
}
