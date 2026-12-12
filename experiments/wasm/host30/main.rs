// Fresh enforcing-mode host invocation for one pair of canonical u32 inputs.
use sha2::{Digest, Sha256};
use soroban_env_host::{
    budget::Budget,
    e2e_invoke::{invoke_host_function, TtlLedgerEntryMeta},
    xdr::*,
    LedgerInfo, VERSION,
};
use std::{env, fs};

fn encode(value: &impl WriteXdr) -> Vec<u8> {
    value.to_xdr(Limits::none()).unwrap()
}

fn entry(data: LedgerEntryData) -> (Option<Vec<u8>>, Option<TtlLedgerEntryMeta>) {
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
    let mut args = env::args().skip(1);
    let bytes = fs::read(args.next().unwrap()).unwrap();
    let amount = args.next().unwrap().parse().unwrap();
    let requested = args.next().unwrap().parse().unwrap();
    assert_eq!(VERSION.pkg, "30.0.1");
    assert_eq!(
        (VERSION.interface.protocol, VERSION.interface.pre_release),
        (30, 0)
    );
    let digest = Sha256::digest(&bytes);
    let hash = Hash(digest.into());
    let contract = ScAddress::Contract(ContractId(Hash([7; 32])));
    let instance = LedgerKeyContractData {
        contract: contract.clone(),
        key: ScVal::LedgerKeyContractInstance,
        durability: ContractDataDurability::Persistent,
    };
    let keys = vec![
        LedgerKey::ContractData(instance.clone()),
        LedgerKey::ContractCode(LedgerKeyContractCode { hash: hash.clone() }),
    ];
    let entries = [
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
    let budget = Budget::default();
    let resources = SorobanResources {
        footprint: LedgerFootprint {
            read_only: keys.clone().try_into().unwrap(),
            read_write: Default::default(),
        },
        instructions: budget
            .get_cpu_insns_remaining()
            .unwrap()
            .try_into()
            .unwrap(),
        disk_read_bytes: 0,
        write_bytes: 0,
    };
    let call = HostFunction::InvokeContract(InvokeContractArgs {
        contract_address: contract,
        function_name: "split".try_into().unwrap(),
        args: vec![ScVal::U32(amount), ScVal::U32(requested)]
            .try_into()
            .unwrap(),
    });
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
        encode(&call),
        encode(&resources),
        &[],
        encode(&AccountId(PublicKey::PublicKeyTypeEd25519(Uint256(
            [1; 32],
        )))),
        std::iter::empty(),
        ledger,
        entries.into_iter(),
        vec![0; 32],
        &mut vec![],
        None,
        None,
    )
    .unwrap();
    let encoded = output.encoded_invoke_result.unwrap();
    assert!(output.encoded_contract_events.is_empty());
    assert_eq!(output.ledger_changes.len(), keys.len());
    for key in keys {
        let row = output
            .ledger_changes
            .iter()
            .find(|row| row.encoded_key == encode(&key))
            .unwrap();
        assert!(row.read_only && row.encoded_new_value.is_none());
        let ttl = row.ttl_change.as_ref().unwrap();
        assert_eq!(
            (ttl.old_live_until_ledger, ttl.new_live_until_ledger),
            (10000, 10000)
        );
    }
    let hex = encoded
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect::<String>();
    println!(
        "{} {} {:x} {amount} {requested} {hex} {} {}",
        VERSION.pkg,
        VERSION.interface.protocol,
        digest,
        budget.get_cpu_insns_consumed().unwrap(),
        budget.get_mem_bytes_consumed().unwrap()
    );
}
