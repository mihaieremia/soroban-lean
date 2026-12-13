use soroban_env_host::{xdr::ContractDataDurability, LedgerInfo};

pub fn max_deadline(info: &LedgerInfo) -> Option<u32> {
    info.max_live_until_ledger_checked()
}

pub fn min_deadline(info: &LedgerInfo, kind: ContractDataDurability) -> Option<u32> {
    info.min_live_until_ledger_checked(kind)
}
