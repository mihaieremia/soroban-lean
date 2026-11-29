// Expose the already-compiled words to the evidence runner.
pub fn native_integer_if_prefixes(
    wasm: &[u8],
    config: &Config,
) -> Vec<[i64; 7]> {
    use crate::Module;

    let engine = Engine::new(config);
    let module = Module::new(&engine, wasm).unwrap();
    module.internal_funcs().map(|(_, body)| {
        let fuel_at = |index| match engine.resolve_instr(body, index) {
            Some(Instruction::ConsumeFuel(fuel)) => fuel.to_u64() as i64,
            _ => panic!("expected a fuel prefix at word {index}"),
        };
        let Some(Instruction::BrIfEqz(else_offset)) = engine.resolve_instr(body, 2) else {
            panic!("expected the conditional dispatch at word 2");
        };
        let Some(Instruction::Br(end_offset)) = engine.resolve_instr(body, 7) else {
            panic!("expected the closing branch at word 7");
        };
        let Some(Instruction::Return(returns)) = engine.resolve_instr(body, 10) else {
            panic!("expected the join to enter return at word 10");
        };
        assert!(engine.resolve_instr(body, 11).is_none());
        [
            fuel_at(0),
            fuel_at(3),
            fuel_at(8),
            i64::from(else_offset.to_i32()),
            i64::from(end_offset.to_i32()),
            i64::from(returns.drop()),
            i64::from(returns.keep()),
        ]
    }).collect()
}
