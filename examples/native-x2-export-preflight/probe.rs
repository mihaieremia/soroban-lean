// Appended to the archived Soroban VM to inspect its native export preflight.
#[doc(hidden)]
pub fn native_x2_export_preflight_probe(wasm: &[u8], non_function: &[u8]) -> Result<(), HostError> {
    use crate::{DiagnosticLevel, Error, LedgerInfo};
    use wasmi::core::ValueType;

    let host = Host::default();
    host.set_diagnostic_level(DiagnosticLevel::None)?;
    host.set_ledger_info(LedgerInfo {
        protocol_version: 30,
        ..Default::default()
    })?;
    let vm = Vm::new(&host, ContractId(crate::xdr::Hash([0; 32])), wasm)?;
    let wrong = Vm::new(&host, ContractId(crate::xdr::Hash([1; 32])), non_function)?;
    let named = |name| Symbol::try_from_small_str(name).expect("fixed small Symbol");
    let run = named("run");
    let expanded: SymbolStr = run.try_into_val(&host)?;
    let name: &str = expanded.as_ref();
    assert_eq!(name, "run");
    let symbol_word = run.to_val().get_payload();
    assert_eq!(symbol_word, 0x037eb30e);

    {
        let store = vm.wasmi_store.try_borrow_or_err()?;
        let external = vm
            .wasmi_instance
            .get_export(&*store, name)
            .expect("run export");
        let func = external.into_func().expect("run function");
        let ty = func.ty(&*store);
        assert!(ty.params().is_empty());
        assert_eq!(ty.results(), &[ValueType::I64]);
    }
    drop(vm.wasmi_store.try_borrow_mut_or_err()?);
    println!(
        "fixture name={name} symbol=0x{symbol_word:016x} params=0 result=i64 cap={}",
        Vm::MAX_VM_ARGS
    );

    let budget = host.budget_cloned();
    let iterations = || {
        Ok::<_, HostError>((
            budget
                .get_tracker(ContractCostType::WasmInsnExec)?
                .iterations,
            budget
                .get_tracker(ContractCostType::DispatchHostFunction)?
                .iterations,
        ))
    };
    let start = iterations()?;
    let absent = named("absent");
    let assert_error = |name: &str, result: Result<Val, HostError>, kind, code| {
        let error = result.expect_err("preflight should fail").error;
        assert_eq!(error, Error::from_type_and_code(kind, code));
        println!("{name} word=0x{:016x}", error.to_val().get_payload());
    };
    assert_error(
        "missing",
        vm.metered_func_call(&host, &absent, &[], false),
        ScErrorType::WasmVm,
        ScErrorCode::MissingValue,
    );
    let noop = vm
        .metered_func_call(&host, &absent, &[], true)?
        .get_payload();
    assert_eq!(noop, Val::VOID.to_val().get_payload());
    println!("noop word=0x{noop:016x}");
    assert_error(
        "non_function",
        wrong.metered_func_call(&host, &named("mem"), &[], false),
        ScErrorType::WasmVm,
        ScErrorCode::UnexpectedType,
    );
    let inputs = vec![wasmi::Value::I64(0); Vm::MAX_VM_ARGS + 1];
    assert_error(
        "argument_cap",
        vm.metered_func_call(&host, &run, &inputs, false),
        ScErrorType::WasmVm,
        ScErrorCode::InvalidInput,
    );
    let held = vm.wasmi_store.try_borrow_mut_or_err()?;
    assert_error(
        "read_contention",
        vm.metered_func_call(&host, &run, &[], false),
        ScErrorType::Context,
        ScErrorCode::InternalError,
    );
    drop(held);
    assert_eq!(iterations()?, start);
    let store = vm.wasmi_store.try_borrow_or_err()?;
    assert_eq!(
        (
            FuelRefillable::fuel_consumed(&*store)?,
            FuelRefillable::fuel_total(&*store)?
        ),
        (0, 0)
    );
    println!("early_paths wasm_iterations=0 dispatches=0 fuel_consumed=0 fuel_total=0");
    Ok(())
}
