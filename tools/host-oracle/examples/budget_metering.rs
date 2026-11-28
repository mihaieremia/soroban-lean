//! Emits the Protocol 30 host observations used by BudgetDispatchVectors.lean.

use soroban_env_host::{
    budget::Budget,
    xdr::{
        ContractCostParamEntry, ContractCostParams, ContractCostType, ExtensionPoint, ScErrorCode,
        ScErrorType,
    },
};

fn params(constant: i64, linear: i64) -> ContractCostParams {
    // The schedule contains only WasmInsnExec and MemAlloc. The remaining models default to zero.
    ContractCostParams(
        vec![
            ContractCostParamEntry {
                ext: ExtensionPoint::V0,
                const_term: 5,
                linear_term: 0,
            },
            ContractCostParamEntry {
                ext: ExtensionPoint::V0,
                const_term: constant,
                linear_term: linear,
            },
        ]
        .try_into()
        .unwrap(),
    )
}

fn main() {
    let budget = Budget::default();
    let input_types: Vec<i32> = ContractCostType::variants()
        .iter()
        .filter(|&&kind| budget.get_tracker(kind).unwrap().inputs.is_some())
        .map(|&kind| kind as i32)
        .collect();
    println!("Input types: {input_types:?}");

    for (cpu_limit, memory_limit, kind, iterations, input) in [
        (100, 100, ContractCostType::MemAlloc, 3, Some(41)),
        (10, 100, ContractCostType::MemAlloc, 3, Some(41)),
        (100, 13, ContractCostType::MemAlloc, 3, Some(41)),
        (11, 14, ContractCostType::MemAlloc, 3, Some(41)),
        (100, 100, ContractCostType::MemAlloc, 3, None),
        (100, 100, ContractCostType::WasmInsnExec, 3, Some(41)),
        (
            u64::MAX,
            u64::MAX,
            ContractCostType::MemAlloc,
            u64::MAX,
            Some(u64::MAX),
        ),
    ] {
        let budget =
            Budget::try_from_configs(cpu_limit, memory_limit, params(3, 3), params(2, 9)).unwrap();
        let result = match budget.bulk_charge(kind, iterations, input) {
            Ok(()) => "none",
            Err(error)
                if error.error.is_type(ScErrorType::Budget)
                    && error.error.is_code(ScErrorCode::InternalError) =>
            {
                "some .internalError"
            }
            Err(error)
                if error.error.is_type(ScErrorType::Budget)
                    && error.error.is_code(ScErrorCode::ExceededLimit) =>
            {
                "some .exceededLimit"
            }
            Err(error) => panic!("unexpected {error:?}"),
        };
        let tracker = budget.get_tracker(kind).unwrap();
        let input = match tracker.inputs {
            None => "none".to_owned(),
            Some(total) => format!("some {total}"),
        };
        println!(
            "({result}, {}, {}, ⟨{}, {input}, {}, {}⟩)",
            budget.get_cpu_insns_consumed().unwrap(),
            budget.get_mem_bytes_consumed().unwrap(),
            tracker.iterations,
            tracker.cpu,
            tracker.mem
        );
    }
}
