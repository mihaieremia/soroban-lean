(module
  (func (export "then_arm") (result i64)
    i32.const -1
    if (result i64)
      i64.const 4294967338
      i64.const 4294967296
      i64.sub
    else
      i64.const 2
    end)
  (func (export "else_arm") (result i64)
    i32.const 0
    if (result i64)
      i64.const 4294967338
      i64.const 4294967296
      i64.sub
    else
      i64.const 2
    end))
