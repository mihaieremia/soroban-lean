use soroban_env_host::{Host, HostError};

pub fn read(host: &Host) -> Result<u32, HostError> {
    host.with_ledger_info(|li| Ok(li.sequence_number))
}
