// Appended to the archived VM module to call and observe the native methods.
#[doc(hidden)]
pub fn native_x2_vm_execution_probe(wasm: &[u8]) -> Result<(), HostError> {
    use crate::{budget::CostTracker, DiagnosticLevel, Error, LedgerInfo};
    use wasmi::core::TrapCode;

    const FIRST_BLOCK_FUEL: u64 = 69;
    const ENOUGH: u64 = 1_000;
    const SHORT: u64 = FIRST_BLOCK_FUEL - 1;

    let host = Host::default();
    host.set_diagnostic_level(DiagnosticLevel::None)?;
    host.set_ledger_info(LedgerInfo {
        protocol_version: 30,
        sequence_number: 123_456,
        ..Default::default()
    })?;
    let vm = Vm::new(&host, ContractId(crate::xdr::Hash([0; 32])), wasm)?;
    let symbol = Symbol::try_from_small_str("run").expect("fixed export");
    let budget = host.budget_cloned();
    let wasm_type = ContractCostType::WasmInsnExec;
    let dispatch_type = ContractCostType::DispatchHostFunction;
    let invoke_type = ContractCostType::InvokeVmFunction;
    let store_fuel = || -> Result<(u64, u64), HostError> {
        let store = vm.wasmi_store.try_borrow_or_err()?;
        Ok((
            FuelRefillable::fuel_consumed(&*store)?,
            FuelRefillable::fuel_total(&*store)?,
        ))
    };
    assert_eq!(store_fuel()?, (0, 0));

    // The production empty-argument and call-entry charges. A small symbol
    // needs no host object access to resolve the Wasmi function name.
    let charge_overhead = || -> Result<(), HostError> {
        Vec::<wasmi::Value>::charge_bulk_init_cpy(0, &host)?;
        host.charge_budget(invoke_type, None)
    };
    let measure = || -> Result<(u64, u32, CostTracker, CostTracker, u64), HostError> {
        Ok((
            budget.get_cpu_insns_consumed()?,
            budget.native_x2_probe_meter_calls()?,
            budget.get_tracker(wasm_type)?,
            budget.get_tracker(dispatch_type)?,
            budget.get_tracker(invoke_type)?.iterations,
        ))
    };
    let before = measure()?;
    charge_overhead()?;
    let after = measure()?;
    let overhead_cpu = after.0 - before.0;
    let overhead_calls = after.1 - before.1;
    assert_eq!(after.4 - before.4, 1);

    let before_rate = budget.get_tracker(wasm_type)?.cpu;
    budget.bulk_charge(wasm_type, 1, None)?;
    let cpu_per_fuel = budget.get_tracker(wasm_type)?.cpu - before_rate;
    assert_eq!(cpu_per_fuel, 4);
    println!("calibration overhead_cpu={overhead_cpu} overhead_calls={overhead_calls} cpu_per_fuel={cpu_per_fuel}");

    let budget_error = Error::from_type_and_code(ScErrorType::Budget, ScErrorCode::ExceededLimit);
    let run = |label: &str, supplied: u64, success: bool| -> Result<(), HostError> {
        let cpu_limit = overhead_cpu + supplied * cpu_per_fuel;
        budget.native_x2_probe_reset_cpu(cpu_limit)?;
        charge_overhead()?;
        assert_eq!(budget.get_wasmi_fuel_remaining()?, supplied);
        budget.native_x2_probe_reset_cpu(cpu_limit)?;

        let (cpu0, meter0, wasm0, dispatch0, invoke0) = measure()?;
        assert_eq!(cpu0, 0);
        assert_eq!(store_fuel()?, (0, 0));
        let result = vm.invoke_function_raw(&host, &symbol, &[], false);
        let (cpu, meter, wasm, dispatch, invoke) = measure()?;
        let (fuel_consumed, fuel_total) = store_fuel()?;
        let cpu_remaining = budget.get_cpu_insns_remaining()?;
        let word = if success {
            let val = result?.get_payload();
            assert_eq!(val, Val::from_u32(30).to_val().get_payload());
            assert_eq!(wasm.iterations - wasm0.iterations, FIRST_BLOCK_FUEL);
            assert_eq!(wasm.cpu - wasm0.cpu, FIRST_BLOCK_FUEL * cpu_per_fuel);
            assert_eq!(dispatch.iterations - dispatch0.iterations, 1);
            assert_eq!(meter - meter0, overhead_calls + 3);
            val
        } else {
            let error = result.expect_err("the first Wasmi block must exhaust fuel");
            assert_eq!(error.error, budget_error);
            assert_eq!(wasm.iterations, wasm0.iterations);
            assert_eq!(wasm.cpu, wasm0.cpu);
            assert_eq!(dispatch.iterations, dispatch0.iterations);
            assert_eq!(dispatch.cpu, dispatch0.cpu);
            assert_eq!(cpu_remaining, supplied * cpu_per_fuel);
            assert_eq!(meter - meter0, overhead_calls + 1);
            error.error.to_val().get_payload()
        };
        assert_eq!(
            cpu,
            overhead_cpu + (wasm.cpu - wasm0.cpu) + (dispatch.cpu - dispatch0.cpu)
        );
        assert_eq!(invoke - invoke0, 1);
        assert_eq!((fuel_consumed, fuel_total), (0, 0));
        println!(
            "{label} cpu_limit={cpu_limit} entry_fuel={supplied} word=0x{word:016x} \
             wasm_iterations={} wasm_cpu={} dispatches={} dispatch_cpu={} invocations={} meter_calls={} \
             cpu_consumed={cpu} cpu_remaining={cpu_remaining} final_fuel_consumed={fuel_consumed} final_fuel_total={fuel_total}",
            wasm.iterations - wasm0.iterations, wasm.cpu - wasm0.cpu, dispatch.iterations - dispatch0.iterations,
            dispatch.cpu - dispatch0.cpu, invoke - invoke0, meter - meter0,
        );
        Ok(())
    };
    run("success", ENOUGH, true)?;
    run("short", SHORT, false)?;

    // Check the raw Wasmi cause using the same linked function and fuel.
    // This separate call leaves the invocation observations above untouched.
    let before_raw = measure()?;
    {
        let mut store = vm.wasmi_store.try_borrow_mut_or_err()?;
        let function = vm
            .wasmi_instance
            .get_func(&*store, "run")
            .expect("fixed export");
        FuelRefillable::add_fuel(&mut *store, SHORT)?;
        let mut result = [wasmi::Value::I64(0)];
        match function.call(&mut *store, &[], &mut result) {
            Err(wasmi::Error::Trap(trap)) => {
                assert!(matches!(trap.trap_code(), Some(TrapCode::OutOfFuel)));
                assert_eq!(Error::from(TrapCode::OutOfFuel), budget_error);
            }
            other => panic!("expected raw Wasmi OutOfFuel, got {other:?}"),
        }
        let consumed = FuelRefillable::fuel_consumed(&*store)?;
        let total = FuelRefillable::fuel_total(&*store)?;
        assert_eq!((consumed, total), (0, SHORT));
        println!("raw_short trap=OutOfFuel fuel_consumed={consumed} fuel_total={total}");
        FuelRefillable::reset_fuel(&mut *store)?;
    }
    let after_raw = measure()?;
    assert_eq!((after_raw.0, after_raw.1), (before_raw.0, before_raw.1));
    Ok(())
}
