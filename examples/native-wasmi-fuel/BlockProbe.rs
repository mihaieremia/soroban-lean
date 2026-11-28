/// Observe the instructions emitted by the pinned interpreter for the exact fixture.
pub fn soroban_x2_compiled_prefix(
    wasm: &[u8],
    config: &Config,
) -> (u64, u32, usize, usize) {
    use crate::Module;

    let engine = Engine::new(config);
    let module = Module::new(&engine, wasm).expect("validated x/2 Wasm fixture");
    let mut functions = module.internal_funcs();
    let (_, body) = functions.next().expect("x/2 fixture has one defined function");
    assert!(functions.next().is_none());

    let Some(Instruction::ConsumeFuel(amount)) = engine.resolve_instr(body, 0) else {
        panic!("the first instruction must reserve the whole block's fuel");
    };
    let Some(Instruction::Call(target)) = engine.resolve_instr(body, 1) else {
        panic!("the second instruction must call an imported function");
    };
    let Some(Instruction::Return(values)) = engine.resolve_instr(body, 2) else {
        panic!("the third instruction must return");
    };
    assert!(engine.resolve_instr(body, 3).is_none());
    (amount.to_u64(), target.to_u32(), usize::from(values.drop()), usize::from(values.keep()))
}
