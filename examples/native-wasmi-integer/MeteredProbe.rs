use soroban_wasmi::{core::TrapCode, Engine, Linker, Module, Store};

fn main() {
    let wasm = include_bytes!("../samples.wasm");
    for base in [1, 7] {
        let engine = Engine::new(&native_config(base));
        let module = Module::new(&engine, &wasm[..]).unwrap();
        let linker = Linker::new(&engine);
        for (name, words) in [("mixed", 14), ("trap", 7)] {
            let charge = words * base;
            for supplied in [charge - 1, charge, charge + 1] {
                let mut store = Store::new(&engine, ());
                store.add_fuel(supplied).unwrap();
                let instance = linker
                    .instantiate(&mut store, &module)
                    .unwrap()
                    .ensure_no_start(&mut store)
                    .unwrap();
                let result = match name {
                    "mixed" => instance
                        .get_typed_func::<(), i64>(&store, name)
                        .unwrap()
                        .call(&mut store, ()),
                    "trap" => instance
                        .get_typed_func::<(), i32>(&store, name)
                        .unwrap()
                        .call(&mut store, ())
                        .map(i64::from),
                    _ => unreachable!(),
                };
                let expected = if supplied < charge {
                    assert!(matches!(
                        result.unwrap_err().trap_code(),
                        Some(TrapCode::OutOfFuel)
                    ));
                    "out_of_fuel"
                } else if name == "trap" {
                    assert!(matches!(
                        result.unwrap_err().trap_code(),
                        Some(TrapCode::IntegerDivisionByZero)
                    ));
                    "division_by_zero"
                } else {
                    assert_eq!(result.unwrap(), 32);
                    "ok_32"
                };
                let consumed = store.fuel_consumed().unwrap();
                assert_eq!(consumed, if supplied < charge { 0 } else { charge });
                println!("{name} {base} {supplied} {consumed} {expected}");
            }
        }
    }
}
