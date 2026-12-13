pub fn escalate(host: &Host, e: Error) -> HostError {
    use soroban_env_host::ErrorHandler;
    host.error(e, "escalating error to VM trap from failed host function call: get_ledger_sequence", &[])
}
