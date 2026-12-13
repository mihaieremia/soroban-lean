// Fresh enforcing invocations. The next call receives precisely the prior written entry and TTL.
use sha2::{Digest, Sha256};
use soroban_env_host::{
    budget::Budget,
    e2e_invoke::{invoke_host_function, TtlLedgerEntryMeta},
    xdr::*,
    LedgerInfo, VERSION,
};
use std::{env, fs};

type Entry = (Option<Vec<u8>>, Option<TtlLedgerEntryMeta>);

fn encode(value: &impl WriteXdr) -> Vec<u8> {
    value.to_xdr(Limits::none()).unwrap()
}

fn hex(raw: &[u8]) -> String {
    raw.iter().map(|b| format!("{b:02x}")).collect()
}

fn entry(data: LedgerEntryData) -> Entry {
    let encoded = encode(&LedgerEntry {
        last_modified_ledger_seq: 99,
        data,
        ext: LedgerEntryExt::V0,
    });
    let meta = TtlLedgerEntryMeta {
        live_until_ledger: 10000,
        entry_size_for_rent: encoded.len().try_into().unwrap(),
    };
    (Some(encoded), Some(meta))
}

fn main() {
    let bytes = fs::read(env::args().nth(1).unwrap()).unwrap();
    assert_eq!(VERSION.pkg, "30.0.1");
    assert_eq!(
        (VERSION.interface.protocol, VERSION.interface.pre_release),
        (30, 0)
    );
    let digest = Sha256::digest(&bytes);
    println!("{} {} {digest:x}", VERSION.pkg, VERSION.interface.protocol);
    let hash = Hash(digest.into());
    let id = ContractId(Hash([7; 32]));
    let contract = ScAddress::Contract(id.clone());
    let source = AccountId(PublicKey::PublicKeyTypeEd25519(Uint256([1; 32])));
    let instance = LedgerKeyContractData {
        contract: contract.clone(),
        key: ScVal::LedgerKeyContractInstance,
        durability: ContractDataDurability::Persistent,
    };
    let slot = LedgerKeyContractData {
        key: ScVal::U32(7),
        ..instance.clone()
    };
    let key = LedgerKey::ContractData(slot.clone());
    let keys = vec![
        LedgerKey::ContractData(instance.clone()),
        LedgerKey::ContractCode(LedgerKeyContractCode { hash: hash.clone() }),
    ];
    let code = vec![
        entry(LedgerEntryData::ContractData(ContractDataEntry {
            ext: ExtensionPoint::V0,
            contract: contract.clone(),
            key: instance.key,
            durability: instance.durability,
            val: ScVal::ContractInstance(ScContractInstance {
                executable: ContractExecutable::Wasm(hash.clone()),
                storage: None,
            }),
        })),
        entry(LedgerEntryData::ContractCode(ContractCodeEntry {
            ext: ContractCodeEntryExt::V0,
            hash,
            code: bytes.try_into().unwrap(),
        })),
    ];
    let mut cell: Entry = (None, None);
    let mut call = |name: &str, index: u32, count: Option<u32>| {
        let write = name != "read";
        let mut args = vec![ScVal::U32(index)];
        if let Some(n) = count {
            args.push(ScVal::U32(n));
        }
        let invocation = InvokeContractArgs {
            contract_address: contract.clone(),
            function_name: name.try_into().unwrap(),
            args: args.try_into().unwrap(),
        };
        let mut ro = keys.clone();
        let mut rw = Vec::new();
        let mut entries = code.clone();
        {
            if write {
                rw.push(key.clone())
            } else {
                ro.push(key.clone())
            }
            entries.push(cell.clone());
        }
        let budget = Budget::default();
        let resources = SorobanResources {
            footprint: LedgerFootprint {
                read_only: ro.try_into().unwrap(),
                read_write: rw.try_into().unwrap(),
            },
            instructions: budget
                .get_cpu_insns_remaining()
                .unwrap()
                .try_into()
                .unwrap(),
            disk_read_bytes: 0,
            write_bytes: 0,
        };
        let ledger = LedgerInfo {
            protocol_version: VERSION.interface.protocol,
            sequence_number: 100,
            min_temp_entry_ttl: 16,
            min_persistent_entry_ttl: 4096,
            max_entry_ttl: 100000,
            ..Default::default()
        };
        let output = invoke_host_function(
            &budget,
            false,
            encode(&HostFunction::InvokeContract(invocation)),
            encode(&resources),
            &[],
            encode(&source),
            std::iter::empty(),
            ledger,
            entries.into_iter(),
            vec![0; 32],
            &mut vec![],
            None,
            None,
        )
        .unwrap();
        assert!(output.encoded_contract_events.is_empty());
        if name == "reject" {
            let error = output.encoded_invoke_result.unwrap_err().error;
            assert!(error.is_type(ScErrorType::Contract) && error.get_code() == 9);
            assert!(output.ledger_changes.is_empty());
            println!("{name} {index} {} rejected - -", count.unwrap());
            return;
        }
        let result = output.encoded_invoke_result.unwrap();
        let changes = output.ledger_changes;
        assert_eq!(changes.len(), 3);
        for k in &keys {
            let row = changes.iter().find(|r| r.encoded_key == encode(k)).unwrap();
            assert!(row.read_only && row.encoded_new_value.is_none());
            let ttl = row.ttl_change.as_ref().unwrap();
            assert_eq!(
                (ttl.old_live_until_ledger, ttl.new_live_until_ledger),
                (10000, 10000)
            );
        }
        let mut stored = "-".to_owned();
        let ttl;
        {
            let row = changes
                .iter()
                .find(|r| r.encoded_key == encode(&key))
                .unwrap();
            assert_eq!(row.read_only, !write);
            let change = row.ttl_change.as_ref().unwrap();
            let old = cell.1.map_or(0, |m| m.live_until_ledger);
            assert_eq!(change.old_live_until_ledger, old);
            let live = change.new_live_until_ledger;
            assert_eq!(live, if write { 4195 } else { old });
            ttl = live.to_string();
            if write {
                let raw = row.encoded_new_value.as_ref().unwrap();
                let entry = LedgerEntry::from_xdr(raw, Limits::none()).unwrap();
                let LedgerEntryData::ContractData(data) = entry.data else {
                    panic!("expected contract data")
                };
                assert_eq!(
                    (&data.contract, &data.key, data.durability),
                    (&contract, &slot.key, slot.durability)
                );
                stored = hex(&encode(&data.val));
                cell = (
                    Some(raw.clone()),
                    Some(TtlLedgerEntryMeta {
                        live_until_ledger: live,
                        entry_size_for_rent: row.new_entry_size_bytes_for_rent,
                    }),
                );
            } else {
                assert!(row.encoded_new_value.is_none());
            }
        }
        let arg = count.map_or_else(|| "-".into(), |v| v.to_string());
        println!("{name} {index} {arg} {} {stored} {ttl}", hex(&result));
    };
    call("edit", 4, Some(7));
    call("read", 4, None);
    call("edit", 9, Some(2));
    call("reject", 4, Some(99));
    call("read", 4, None);
    call("edit", 4, Some(u32::MAX));
    call("read", 9, None);
    call("erase", 9, None);
    call("read", 9, None);
    call("read", 4, None);
    call("erase", 4, None);
    call("read", 4, None);
}
