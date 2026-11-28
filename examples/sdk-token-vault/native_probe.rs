// Appended to the archived e2e module to build the embedder's rent-sized inputs.
#[doc(hidden)]
pub fn native_sdk_vault_probe(vault_wasm: &[u8], token_wasm: &[u8]) -> Result<(), HostError> {
    use crate::xdr::{
        AccountId, ContractCodeEntry, ContractCodeEntryExt, ContractDataEntry, ContractExecutable,
        ContractId, ExtensionPoint, Hash, InvokeContractArgs, LedgerEntryExt,
        LedgerKeyContractCode, LedgerKeyContractData, Limits, PublicKey, ReadXdr, ScAddress,
        ScContractInstance, ScVal, SorobanAuthorizationEntry, SorobanAuthorizedFunction,
        SorobanAuthorizedInvocation, SorobanCredentials, Uint256, WriteXdr,
    };
    use sha2::{Digest, Sha256};

    let limits = Limits::none();
    let donor_account = AccountId(PublicKey::PublicKeyTypeEd25519(Uint256([1; 32])));
    let donor = ScVal::Address(ScAddress::Account(donor_account.clone()));
    let vault_address = ScAddress::Contract(ContractId(Hash([
        0x85, 0x7d, 0x89, 0x5e, 0xae, 0x30, 0x7c, 0x88, 0x25, 0xb5, 0xb1, 0x32, 0xdb, 0x6d, 0x49,
        0x7c, 0x10, 0x1b, 0x95, 0x2a, 0x62, 0x3f, 0x77, 0xdd, 0xaa, 0xc1, 0x90, 0x58, 0xf2, 0x62,
        0x55, 0xf6,
    ])));
    let token_address = ScAddress::Contract(ContractId(Hash([
        0x4b, 0x8d, 0x7f, 0xf5, 0x33, 0x8b, 0x59, 0xe0, 0x70, 0x35, 0xd7, 0xd4, 0x6b, 0x0b, 0x0c,
        0x21, 0x47, 0x19, 0x3e, 0x1b, 0x90, 0xf5, 0xbd, 0x77, 0x72, 0x0e, 0x34, 0xbd, 0x3c, 0xa7,
        0x2a, 0x00,
    ])));
    let vault = ScVal::Address(vault_address.clone());
    let token = ScVal::Address(token_address.clone());
    let source = donor_account.to_xdr(limits.clone()).unwrap();

    let data_key = |contract: &ScAddress, key: &ScVal| {
        LedgerKey::ContractData(LedgerKeyContractData {
            contract: contract.clone(),
            key: key.clone(),
            durability: ContractDataDurability::Persistent,
        })
    };
    let data_entry = |contract: &ScAddress, key: &ScVal, val| {
        LedgerEntryData::ContractData(ContractDataEntry {
            ext: ExtensionPoint::V0,
            contract: contract.clone(),
            key: key.clone(),
            durability: ContractDataDurability::Persistent,
            val,
        })
    };
    let contract = |address: &ScAddress, bytes: &[u8]| {
        let hash = Hash(Sha256::digest(bytes).into());
        let instance = ScVal::LedgerKeyContractInstance;
        [
            (
                LedgerKey::ContractCode(LedgerKeyContractCode { hash: hash.clone() }),
                LedgerEntryData::ContractCode(ContractCodeEntry {
                    ext: ContractCodeEntryExt::V0,
                    hash: hash.clone(),
                    code: bytes.to_vec().try_into().unwrap(),
                }),
            ),
            (
                data_key(address, &instance),
                data_entry(
                    address,
                    &instance,
                    ScVal::ContractInstance(ScContractInstance {
                        executable: ContractExecutable::Wasm(hash),
                        storage: None,
                    }),
                ),
            ),
        ]
    };
    let read_only: Vec<_> = contract(&vault_address, vault_wasm)
        .into_iter()
        .chain(contract(&token_address, token_wasm))
        .collect();
    let donor_balance = data_key(&token_address, &donor);
    let vault_balance = data_key(&token_address, &vault);
    let receipt = data_key(&vault_address, &donor);
    let resources = SorobanResources {
        footprint: LedgerFootprint {
            read_only: read_only
                .iter()
                .map(|(key, _)| key.clone())
                .collect::<Vec<_>>()
                .try_into()
                .unwrap(),
            read_write: vec![
                donor_balance.clone(),
                vault_balance.clone(),
                receipt.clone(),
            ]
            .try_into()
            .unwrap(),
        },
        instructions: 10_000_000,
        disk_read_bytes: 0,
        write_bytes: 0,
    }
    .to_xdr(limits.clone())
    .unwrap();
    let ledger = LedgerInfo {
        protocol_version: 30,
        sequence_number: 0,
        min_temp_entry_ttl: 16,
        min_persistent_entry_ttl: 4096,
        max_entry_ttl: 6312000,
        ..Default::default()
    };
    let encode_entry = |data: LedgerEntryData| -> Result<_, HostError> {
        let entry = LedgerEntry {
            last_modified_ledger_seq: 0,
            data,
            ext: LedgerEntryExt::V0,
        };
        let bytes = entry.to_xdr(limits.clone()).unwrap();
        let size = entry_size_for_rent(&Budget::default(), &entry, bytes.len() as u32)?;
        Ok((
            Some(bytes),
            Some(TtlLedgerEntryMeta {
                live_until_ledger: 4095,
                entry_size_for_rent: size,
            }),
        ))
    };
    let encoded_read_only = read_only
        .into_iter()
        .map(|(_, data)| encode_entry(data))
        .collect::<Result<Vec<_>, _>>()?;
    let balances = [
        encode_entry(data_entry(&token_address, &donor, ScVal::U32(100)))?,
        encode_entry(data_entry(&token_address, &vault, ScVal::U32(10)))?,
    ];
    let invoke =
        |budget: &Budget, amount, abort, transfer_granted, old_receipt| -> Result<_, HostError> {
            let deposit = InvokeContractArgs {
                contract_address: vault_address.clone(),
                function_name: "deposit".try_into().unwrap(),
                args: vec![
                    token.clone(),
                    donor.clone(),
                    ScVal::U32(amount),
                    ScVal::Bool(abort),
                ]
                .try_into()
                .unwrap(),
            };
            let child = SorobanAuthorizedInvocation {
                function: SorobanAuthorizedFunction::ContractFn(InvokeContractArgs {
                    contract_address: token_address.clone(),
                    function_name: "transfer".try_into().unwrap(),
                    args: vec![donor.clone(), vault.clone(), ScVal::U32(amount)]
                        .try_into()
                        .unwrap(),
                }),
                sub_invocations: Vec::new().try_into().unwrap(),
            };
            let auth = SorobanAuthorizationEntry {
                credentials: SorobanCredentials::SourceAccount,
                root_invocation: SorobanAuthorizedInvocation {
                    function: SorobanAuthorizedFunction::ContractFn(deposit.clone()),
                    sub_invocations: if transfer_granted {
                        vec![child]
                    } else {
                        vec![]
                    }
                    .try_into()
                    .unwrap(),
                },
            }
            .to_xdr(limits.clone())
            .unwrap();
            let receipt =
                encode_entry(data_entry(&vault_address, &donor, ScVal::U32(old_receipt)))?;
            let entries = encoded_read_only
                .iter()
                .cloned()
                .chain(balances.iter().cloned())
            .chain([receipt])
            .collect::<Vec<_>>();
            let mut diagnostics = Vec::new();
            invoke_host_function(
                budget,
                true,
                HostFunction::InvokeContract(deposit)
                    .to_xdr(limits.clone())
                    .unwrap(),
                resources.clone(),
                &[],
                source.clone(),
                [auth].into_iter(),
                ledger.clone(),
            entries.into_iter(),
                vec![0; 32],
                &mut diagnostics,
                None,
                None,
            )
        };

    let check_rejected = |outcome: InvokeHostFunctionResult, expected: crate::Error| {
        assert_eq!(
            outcome
                .encoded_invoke_result
                .expect_err("invocation must fail")
                .error,
            expected
        );
        assert!(outcome.ledger_changes.is_empty());
        assert!(outcome.encoded_contract_events.is_empty());
    };
    let auth_error =
        crate::Error::from_type_and_code(ScErrorType::Auth, ScErrorCode::InvalidAction);
    let late_error = crate::Error::from_contract_error(43);
    let mut reference_cpu = 0;
    for amount in 0..=100 {
        let budget = Budget::default();
        let success = invoke(&budget, amount, false, true, 7)?;
        assert_eq!(
            ScVal::from_xdr(success.encoded_invoke_result?, limits.clone()).unwrap(),
            ScVal::Void
        );
        assert_eq!(success.ledger_changes.len(), 7);
        for (key, expected) in [
            (&donor_balance, 100 - amount),
            (&vault_balance, 10 + amount),
            (&receipt, 7 + amount),
        ] {
            let change = success
                .ledger_changes
                .iter()
                .find(|change| {
                    LedgerKey::from_xdr(&change.encoded_key, limits.clone()).unwrap() == *key
                })
                .expect("writable ledger change");
            assert!(!change.read_only);
            let encoded = change.encoded_new_value.as_ref().expect("updated entry");
            let entry = LedgerEntry::from_xdr(encoded, limits.clone()).unwrap();
            let LedgerEntryData::ContractData(data) = entry.data else {
                panic!("writable change must encode a contract data entry");
            };
            assert_eq!(data.val, ScVal::U32(expected));
        }
        assert!(success.encoded_contract_events.is_empty());
        if amount == 25 {
            reference_cpu = budget.get_cpu_insns_consumed()?;
        }

        check_rejected(
            invoke(&Budget::default(), amount, false, false, 7)?,
            auth_error,
        );
        let late_budget = Budget::default();
        check_rejected(invoke(&late_budget, amount, true, true, 7)?, late_error);
        assert_eq!(
            late_budget
                .get_tracker(ContractCostType::InvokeVmFunction)?
                .iterations,
            2
        );
    }
    println!("amounts=0..100 committed=101 missing_transfer_auth=101 late_abort=101");
    println!("deposit25 donor_balance=75 vault_balance=35 receipt=32");
    let overflow =
        crate::Error::from_type_and_code(ScErrorType::WasmVm, ScErrorCode::InvalidAction);
    let overflow_budget = Budget::default();
    check_rejected(
        invoke(&overflow_budget, 1, false, true, u32::MAX)?,
        overflow,
    );
    assert_eq!(
        overflow_budget
            .get_tracker(ContractCostType::InvokeVmFunction)?
            .iterations,
        2
    );
    println!("receipt_overflow error=WasmVm/InvalidAction ledger_changes=0 events=0");

    let budget_error =
        crate::Error::from_type_and_code(ScErrorType::Budget, ScErrorCode::ExceededLimit);
    assert!(reference_cpu > 0);
    let mut inner_rejection = false;
    for fraction in [25, 40, 55, 70, 85, 95] {
        let budget = Budget::default();
        budget.sdk_vault_probe_limit_cpu(reference_cpu * fraction / 100)?;
        match invoke(&budget, 25, false, true, 7) {
            Ok(rejected) => {
                check_rejected(rejected, budget_error);
                inner_rejection = true;
                break;
            }
            Err(error) => assert_eq!(error.error, budget_error),
        }
    }
    assert!(
        inner_rejection,
        "expected budget exhaustion inside the enforcing invocation"
    );
    println!("budget_exhaustion error=Budget/ExceededLimit ledger_changes=0 events=0");
    Ok(())
}
