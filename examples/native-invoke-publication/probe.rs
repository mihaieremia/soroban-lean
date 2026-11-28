// Appended to the pinned e2e module for access to its rent-sized input entries.
#[doc(hidden)]
pub fn native_invoke_publication_probe(wasm: &[u8]) -> Result<(), HostError> {
    use crate::xdr::{
        ContractCodeEntry, ContractCodeEntryExt, ContractDataEntry, ContractEvent,
        ContractEventBody, ContractEventType, ContractExecutable, ContractId, ExtensionPoint, Hash,
        InvokeContractArgs, LedgerEntryExt, LedgerKeyContractCode, LedgerKeyContractData, Limits,
        PublicKey, ReadXdr, ScAddress, ScContractInstance, ScVal, Uint256, WriteXdr,
    };
    use sha2::{Digest, Sha256};

    let limits = Limits::none();
    let id = ContractId(Hash([1; 32]));
    let address = ScAddress::Contract(id.clone());
    let hash = Hash(Sha256::digest(wasm).into());
    let instance_key = ScVal::LedgerKeyContractInstance;
    let key_data = |key| {
        LedgerKey::ContractData(LedgerKeyContractData {
            contract: address.clone(),
            key,
            durability: ContractDataDurability::Persistent,
        })
    };
    let code_key = LedgerKey::ContractCode(LedgerKeyContractCode { hash: hash.clone() });
    let data_key = key_data(ScVal::U32(7));
    let resources = SorobanResources {
        footprint: LedgerFootprint {
            read_only: vec![code_key, key_data(instance_key.clone())]
                .try_into()
                .unwrap(),
            read_write: vec![data_key.clone()].try_into().unwrap(),
        },
        instructions: 10_000_000,
        disk_read_bytes: 0,
        write_bytes: 0,
    };
    let instance = LedgerEntryData::ContractData(ContractDataEntry {
        ext: ExtensionPoint::V0,
        contract: address.clone(),
        key: instance_key,
        durability: ContractDataDurability::Persistent,
        val: ScVal::ContractInstance(ScContractInstance {
            executable: ContractExecutable::Wasm(hash.clone()),
            storage: None,
        }),
    });
    let code = LedgerEntryData::ContractCode(ContractCodeEntry {
        ext: ContractCodeEntryExt::V0,
        hash,
        code: wasm.to_vec().try_into().unwrap(),
    });
    let ledger = LedgerInfo {
        protocol_version: 30,
        sequence_number: 100,
        min_temp_entry_ttl: 16,
        min_persistent_entry_ttl: 16,
        max_entry_ttl: 4096,
        ..Default::default()
    };
    let source = AccountId(PublicKey::PublicKeyTypeEd25519(Uint256([2; 32])));
    let encode_entry = |data| -> Result<(Option<Vec<u8>>, Option<TtlLedgerEntryMeta>), HostError> {
        let entry = LedgerEntry {
            last_modified_ledger_seq: 0,
            data,
            ext: LedgerEntryExt::V0,
        };
        let bytes = entry.to_xdr(limits.clone()).unwrap();
        let entry_size_for_rent =
            entry_size_for_rent(&Budget::default(), &entry, bytes.len() as u32)?;
        Ok((
            Some(bytes),
            Some(TtlLedgerEntryMeta {
                live_until_ledger: 500,
                entry_size_for_rent,
            }),
        ))
    };
    let entries = vec![encode_entry(code)?, encode_entry(instance)?, (None, None)];
    let execute = |method: &str| -> Result<_, HostError> {
        let mut diagnostics = Vec::new();
        let call = HostFunction::InvokeContract(InvokeContractArgs {
            contract_address: address.clone(),
            function_name: method.try_into().unwrap(),
            args: Vec::new().try_into().unwrap(),
        });
        let output = invoke_host_function(
            &Budget::default(),
            true,
            call.to_xdr(limits.clone()).unwrap(),
            resources.to_xdr(limits.clone()).unwrap(),
            &[],
            source.to_xdr(limits.clone()).unwrap(),
            std::iter::empty::<Vec<u8>>(),
            ledger.clone(),
            entries.clone().into_iter(),
            vec![0; 32],
            &mut diagnostics,
            None,
            None,
        )?;
        Ok((output, diagnostics))
    };

    let (accepted, _) = execute("commit")?;
    let value = ScVal::from_xdr(accepted.encoded_invoke_result?, limits.clone()).unwrap();
    assert_eq!(value, ScVal::U32(42));
    assert_eq!(accepted.ledger_changes.len(), 3);
    let written = accepted
        .ledger_changes
        .iter()
        .find(|change| {
            LedgerKey::from_xdr(&change.encoded_key, limits.clone()).unwrap() == data_key
        })
        .expect("contract data change");
    assert!(!written.read_only);
    let written =
        LedgerEntry::from_xdr(written.encoded_new_value.as_ref().unwrap(), limits.clone()).unwrap();
    match written.data {
        LedgerEntryData::ContractData(entry) => assert_eq!(entry.val, ScVal::U32(42)),
        _ => panic!("expected ContractData"),
    }
    assert_eq!(accepted.encoded_contract_events.len(), 1);
    let event =
        ContractEvent::from_xdr(&accepted.encoded_contract_events[0], limits.clone()).unwrap();
    assert_eq!(event.type_, ContractEventType::Contract);
    assert_eq!(event.contract_id, Some(id));
    let ContractEventBody::V0(payload) = event.body;
    assert_eq!(payload.data, ScVal::U32(42));
    println!("commit return=u32:42 footprint_changes=3 data_write=u32:42 published_events=1");

    let (rejected, diagnostics) = execute("reject")?;
    let error = rejected
        .encoded_invoke_result
        .expect_err("contract rejection");
    assert_eq!(error.error, Error::from_contract_error(55));
    assert!(rejected.ledger_changes.is_empty());
    assert!(rejected.encoded_contract_events.is_empty());
    let saw_failed_event = diagnostics.iter().any(|record| {
        let ContractEventBody::V0(payload) = &record.event.body;
        record.event.type_ == ContractEventType::Contract
            && !record.in_successful_contract_call
            && payload.data == ScVal::U32(42)
    });
    assert!(saw_failed_event);
    println!("reject inner_error=contract:55 footprint_changes=0 published_events=0 failed_event_in_diagnostics=true");
    Ok(())
}
