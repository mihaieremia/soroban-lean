(module
  (@custom "contractenvmetav0" "\00\00\00\00\00\00\00\1e\00\00\00\00")
  (import "l" "_" (func $put (param i64 i64 i64) (result i64)))
  (import "v" "_" (func $vec (result i64)))
  (import "x" "1" (func $event (param i64 i64) (result i64)))
  (import "x" "5" (func $fail (param i64) (result i64)))

  (func $stage
    i64.const 0x700000004
    i64.const 0x2a00000004
    i64.const 1
    call $put
    drop
    call $vec
    i64.const 0x2a00000004
    call $event
    drop)

  (func (export "commit") (result i64)
    call $stage
    i64.const 0x2a00000004)

  (func (export "reject") (result i64)
    call $stage
    i64.const 0x3700000003
    call $fail))
