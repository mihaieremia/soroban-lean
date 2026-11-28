(module
  (@custom "contractenvmetav0" "\00\00\00\00\00\00\00\1e\00\00\00\00")
  (import "a" "_" (func $require (param i64 i64) (result i64)))
  (import "v" "_" (func $vec_new (result i64)))

  ;; Project empty auth arguments so the same credentials cover the abort and retry.
  (func (export "verify") (param $account i64) (param $abort i64) (result i64)
    (drop (call $require (local.get $account) (call $vec_new)))
    (if (i64.eq (local.get $abort) (i64.const 0x100000004))
      (then unreachable))
    (i64.const 2)))
