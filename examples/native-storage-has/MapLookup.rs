
#[allow(dead_code)]
pub(crate) fn native_footprint_get<'a>(
    map: &'a crate::storage::FootprintMap,
    key: &std::rc::Rc<crate::xdr::LedgerKey>,
    budget: &Budget,
) -> Result<Option<&'a crate::storage::AccessType>, HostError> {
    map.get::<std::rc::Rc<crate::xdr::LedgerKey>>(key, budget)
}

#[allow(dead_code)]
pub(crate) fn native_storage_get<'a>(
    map: &'a crate::storage::StorageMap,
    key: &std::rc::Rc<crate::xdr::LedgerKey>,
    budget: &Budget,
) -> Result<Option<&'a Option<crate::storage::HostEntryWithLiveUntil>>, HostError> {
    map.get::<std::rc::Rc<crate::xdr::LedgerKey>>(key, budget)
}

#[allow(dead_code)]
pub(crate) fn native_footprint_entry_size() -> [u8; crate::storage::FootprintMap::ENTRY_SIZE as usize] {
    [0; crate::storage::FootprintMap::ENTRY_SIZE as usize]
}

#[allow(dead_code)]
pub(crate) fn native_storage_entry_size() -> [u8; crate::storage::StorageMap::ENTRY_SIZE as usize] {
    [0; crate::storage::StorageMap::ENTRY_SIZE as usize]
}
