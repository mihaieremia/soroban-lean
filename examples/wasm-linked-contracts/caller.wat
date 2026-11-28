(module
  (@custom "contractenvmetav0" "\00\00\00\00\00\00\00\1e\00\00\00\00")
  (import "d" "_" (func $call (param i64 i64 i64) (result i64)))
  (import "d" "0" (func $try_call (param i64 i64 i64) (result i64)))
  (import "v" "_" (func $vec_new (result i64)))
  (import "v" "6" (func $vec_push_back (param i64 i64) (result i64)))
  (import "l" "_" (func $put (param i64 i64 i64) (result i64)))
  (import "l" "1" (func $get (param i64 i64) (result i64)))
  (import "x" "1" (func $event (param i64 i64) (result i64)))
  (import "x" "5" (func $fail (param i64) (result i64)))

  (func $single (param $value i64) (result i64)
    (call $vec_push_back (call $vec_new) (local.get $value)))

  (func $begin (param $value i64)
    ;; Both contracts use persistent u32 key 0. Each stores its own value.
    (drop (call $put (i64.const 4) (local.get $value) (i64.const 1)))
    ;; Public event topics encode steps as u32 values 1 (before) and 3 (after).
    (drop (call $event (call $single (i64.const 0x100000004)) (local.get $value))))

  (func $end (param $value i64)
    (drop (call $event (call $single (i64.const 0x300000004)) (local.get $value))))

  (func (export "relay") (param $target i64) (param $method i64) (param $value i64) (result i64)
    (call $call (local.get $target) (local.get $method) (call $single (local.get $value))))

  (func $run (export "run") (param $target i64) (param $method i64) (param $value i64) (result i64)
    (local $result i64)
    (call $begin (local.get $value))
    (local.set $result
      (call $call (local.get $target) (local.get $method) (call $single (local.get $value))))
    (call $end (local.get $result))
    (local.get $result))

  (func (export "catch") (param $target i64) (param $method i64) (param $value i64) (result i64)
    (local $result i64)
    (call $begin (local.get $value))
    ;; Return the caught value inside a vector so that an Error remains data.
    (local.set $result
      (call $single
        (call $try_call (local.get $target) (local.get $method) (call $single (local.get $value)))))
    (call $end (local.get $result))
    (local.get $result))

  (func (export "abort") (param $target i64) (param $method i64) (param $value i64) (result i64)
    (drop (call $run (local.get $target) (local.get $method) (local.get $value)))
    (call $fail (i64.const 0x2b00000003))) ;; Contract error 43.

  (func (export "read") (param i64) (result i64)
    (call $get (i64.const 4) (i64.const 1))))
