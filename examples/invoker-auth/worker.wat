(module
  (@custom "contractenvmetav0" "\00\00\00\00\00\00\00\1e\00\00\00\00")
  (import "a" "0" (func $require_auth (param i64) (result i64)))
  (import "a" "_" (func $require_for_args (param i64 i64) (result i64)))
  (import "d" "_" (func $call (param i64 i64 i64) (result i64)))
  (import "d" "0" (func $try_call (param i64 i64 i64) (result i64)))
  (import "v" "_" (func $vec_new (result i64)))
  (import "v" "6" (func $push (param i64 i64) (result i64)))
  (import "x" "5" (func $fail (param i64) (result i64)))

  (func $one (param $value i64) (result i64)
    (call $push (call $vec_new) (local.get $value)))

  (func $pair (param $first i64) (param $second i64) (result i64)
    (call $push (call $one (local.get $first)) (local.get $second)))

  (func (export "dispatch") (param $target i64) (param $method i64)
      (param $owner i64) (param $amount i64) (result i64)
    (call $call (local.get $target) (local.get $method)
      (call $pair (local.get $owner) (local.get $amount))))

  (func (export "leaf") (param $owner i64) (param $amount i64) (result i64)
    (drop (call $require_auth (local.get $owner)))
    (local.get $amount))

  (func (export "double") (param $owner i64) (param $amount i64) (result i64)
    (drop (call $require_auth (local.get $owner)))
    (drop (call $require_auth (local.get $owner)))
    (local.get $amount))

  (func (export "project") (param $owner i64) (param $amount i64) (result i64)
    (drop (call $require_for_args (local.get $owner) (call $one (local.get $amount))))
    (local.get $amount))

  (func (export "projfail") (param $owner i64) (param $amount i64) (param $flag i64) (result i64)
    (drop (call $require_for_args (local.get $owner) (call $one (local.get $amount))))
    (if (i64.eq (local.get $flag) (i64.const 0x100000004))
      (then (drop (call $fail (i64.const 0x2a00000003)))))
    (local.get $amount))

  (func (export "innertry") (param $target i64) (param $owner i64) (param $amount i64) (result i64)
    (local $args i64)
    (local.set $args (call $pair (local.get $owner) (local.get $amount)))
    (call $pair
      (call $try_call (local.get $target) (i64.const 0xd77d2fae6bb10e)
        (call $push (local.get $args) (i64.const 0x100000004)))
      (call $try_call (local.get $target) (i64.const 0xd77d2fae6bb10e)
        (call $push (local.get $args) (i64.const 4)))))

  (func (export "branch") (param $branch i64) (param $target i64)
      (param $owner i64) (param $amount i64) (result i64)
    (call $call (local.get $branch) (i64.const 0xe77aaac6a9ab0e)
      (call $push (call $pair (local.get $target) (local.get $owner)) (local.get $amount))))

  (func (export "treeleaf") (param $target i64) (param $owner i64) (param $amount i64) (result i64)
    (drop (call $require_auth (local.get $owner)))
    (call $call (local.get $target) (i64.const 0xc6a9ab0e)
      (call $pair (local.get $owner) (local.get $amount))))

  (func (export "fail") (result i64)
    (call $fail (i64.const 0x2a00000003)))

  (func (export "noop") (result i64)
    (i64.const 2))
)
