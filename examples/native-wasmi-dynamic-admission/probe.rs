// Appended inside the pinned Wasmi func module to call the actual private verifier.
#[cfg(feature = "std")]
#[doc(hidden)]
pub fn native_dynamic_admission_probe(wasm: &[u8]) {
    use crate::{core::ValueType, Linker, Module, Store};

    let engine = Engine::default();
    let mut store = Store::new(&engine, ());
    let result_types = [
        ValueType::I32,
        ValueType::I64,
        ValueType::F32,
        ValueType::F64,
        ValueType::FuncRef,
        ValueType::ExternRef,
    ];
    let host = Func::new(
        &mut store,
        FuncType::new([ValueType::I32], result_types),
        |_, _, _| panic!("the verifier must not invoke the function"),
    );

    // Each failure competes with a wrong result length. Zero Wasm execution
    // is sufficient here: these are direct calls to the native pre-engine method.
    let mut sentinel = [Value::I64(91)];
    let length_error =
        host.verify_and_prepare_inputs_outputs(store.as_context(), &[], &mut sentinel);
    assert!(matches!(
        length_error,
        Err(FuncError::MismatchingParameterLen)
    ));
    assert!(matches!(sentinel, [Value::I64(91)]));
    println!("input_length error=MismatchingParameterLen output_preserved=true");

    let type_error =
        host.verify_and_prepare_inputs_outputs(store.as_context(), &[Value::I64(7)], &mut sentinel);
    assert!(matches!(
        type_error,
        Err(FuncError::MismatchingParameterType)
    ));
    assert!(matches!(sentinel, [Value::I64(91)]));
    println!("input_type error=MismatchingParameterType output_preserved=true");

    let output_error =
        host.verify_and_prepare_inputs_outputs(store.as_context(), &[Value::I32(7)], &mut sentinel);
    assert!(matches!(output_error, Err(FuncError::MismatchingResultLen)));
    assert!(matches!(sentinel, [Value::I64(91)]));
    println!("output_length error=MismatchingResultLen output_preserved=true");

    let mut defaults = vec![Value::I64(91); result_types.len()];
    host.verify_and_prepare_inputs_outputs(store.as_context(), &[Value::I32(7)], &mut defaults)
        .unwrap();
    assert!(defaults.iter().map(Value::ty).eq(result_types));
    assert_eq!(defaults[0].i32(), Some(0));
    assert_eq!(defaults[1].i64(), Some(0));
    assert_eq!(defaults[2].f32().unwrap().to_bits(), 0);
    assert_eq!(defaults[3].f64().unwrap().to_bits(), 0);
    assert!(defaults[4].funcref().unwrap().is_null());
    assert!(defaults[5].externref().unwrap().is_null());
    println!("defaults output=i32:0,i64:0,f32:0,f64:0,funcref:null,externref:null");

    let module = Module::new(&engine, wasm).unwrap();
    let mut linker = Linker::new(&engine);
    linker
        .func_wrap("x", "2", || -> i64 {
            panic!("the verifier must not run x/2")
        })
        .unwrap();
    let instance = linker
        .instantiate(&mut store, &module)
        .unwrap()
        .ensure_no_start(&mut store)
        .unwrap();
    let run = instance.get_func(&store, "run").unwrap();
    let signature = run.ty(&store);
    assert!(signature.params().is_empty());
    assert_eq!(signature.results(), &[ValueType::I64]);
    let mut output = [Value::I32(88)];
    run.verify_and_prepare_inputs_outputs(store.as_context(), &[], &mut output)
        .unwrap();
    assert!(matches!(output, [Value::I64(0)]));
    println!("fixture export=run inputs=0 output=i64:0 engine_entered=false");
}
