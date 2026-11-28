// Appended to the pinned func_info.rs. The environment macro supplies the row.
macro_rules! project_x2_row {
    ($module:literal, $field:literal, , , get_ledger_version, ()) => {
        const _: for<'a> fn(wasmi::Caller<'a, Host>) -> Result<(i64,), wasmi::core::Trap> =
            dispatch::get_ledger_version;
        const _: () = assert!($module.len() == 1 && $field.len() == 1);

        // 0: different symbol; 1: incompatible Wasm signature; 2: resolves to x/2.
        #[allow(dead_code)]
        pub(crate) fn native_x2_link_projection(
            module: u8,
            field: u8,
            params: u32,
            results: u32,
            result_is_i64: bool,
        ) -> u8 {
            const MODULE: u8 = $module.as_bytes()[0];
            const FIELD: u8 = $field.as_bytes()[0];
            if module != MODULE || field != FIELD {
                return 0;
            }
            let result_is_wasmi_i64 =
                matches!(<i64 as wasmi::WasmType>::ty(), wasmi::core::ValueType::I64);
            if params != fn_arity!(())
                || results != <(i64,) as wasmi::WasmTypeList>::LEN as u32
                || result_is_i64 != result_is_wasmi_i64
            {
                return 1;
            }
            2
        }
    };
    ($module:literal, $field:literal, $($rest:tt)*) => {};
}

macro_rules! project_x2_environment {
    {
        $(
            $(#[$mod_attr:meta])*
            mod $mod:ident $module:literal {
                $(
                    $(#[$fn_attr:meta])*
                    { $field:literal, $($min:literal)?, $($max:literal)?,
                      fn $name:ident $args:tt -> $result:ty }
                )*
            }
        )*
    } => {
        $(
            $(project_x2_row!($module, $field, $($min)?, $($max)?, $name, $args);)*
        )*
    };
}

call_macro_with_all_host_functions! { project_x2_environment }
