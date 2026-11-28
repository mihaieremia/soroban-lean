(module
  (func (export "mixed") (result i64)
    i64.const 4294967338
    i64.const 4294967296
    i64.sub
    i32.wrap_i64
    i32.const 1
    i32.shr_u
    i32.const 21
    i32.eq
    i32.eqz
    i32.clz
    i32.extend8_s
    i64.extend_i32_u)
  (func (export "trap") (result i32)
    i32.const 1
    i32.const 0
    i32.div_u
    i32.const 2
    i32.add))
