(module
  (@custom "contractenvmetav0" "\00\00\00\00\00\00\00\1d\00\00\00\00")
  (func (export "credit") (param i64 i64) (result i64)
    local.get 0
    i64.const 8
    i64.shr_u
    local.get 1
    i64.const 8
    i64.shr_u
    i64.add
    i64.const 8
    i64.shl
    i64.const 6
    i64.or))
