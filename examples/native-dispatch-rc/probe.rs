use soroban_env_host::{xdr::ContractCostType, Host, LedgerInfo};
use wasmi::{Caller, Engine, Func, Store};

fn main() {
    let engine = Engine::default();
    let mut store = Store::new(&engine, Host::default());
    assert!(store.data().can_finish());
    let cpu_before = store
        .data()
        .budget_cloned()
        .get_cpu_insns_consumed()
        .unwrap();

    let dispatch = Func::wrap(&mut store, move |caller: Caller<'_, Host>| {
        let host = caller.data().clone();
        assert!(host.is_same(caller.data()));
        assert!(!caller.data().can_finish());
        host.set_ledger_info(LedgerInfo {
            protocol_version: 30,
            ..LedgerInfo::default()
        })
        .unwrap();
        let budget = host.budget_cloned();
        host.charge_budget(ContractCostType::DispatchHostFunction, None)
            .unwrap();
        assert!(budget.get_cpu_insns_consumed().unwrap() > cpu_before);
        drop(host);
        assert!(caller.data().can_finish());
        assert_eq!(caller.data().get_ledger_protocol_version().unwrap(), 30);
        budget.get_cpu_insns_consumed().unwrap() as i64
    });

    let cpu_after = dispatch
        .typed::<(), i64>(&store)
        .unwrap()
        .call(&mut store, ())
        .unwrap() as u64;
    assert_eq!(
        store
            .data()
            .budget_cloned()
            .get_cpu_insns_consumed()
            .unwrap(),
        cpu_after
    );
    assert_eq!(store.data().get_ledger_protocol_version().unwrap(), 30);
    assert!(store.data().can_finish());
    println!("protocol=30 cpu_before={cpu_before} cpu_after={cpu_after} host_unique=true");
}
