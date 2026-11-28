(module
  (@custom "contractenvmetav0" "\00\00\00\00\00\00\00\1e\00\00\00\00")
  (import "a" "4" (func $address (param i64) (result i64)))
  (import "a" "5" (func $id (param i64) (result i64)))
  (import "a" "7" (func $decode (param i64) (result i64)))
  (import "a" "8" (func $encode (param i64) (result i64)))
  (import "b" "_" (func $serialize (param i64) (result i64)))
  (import "b" "0" (func $deserialize (param i64) (result i64)))
  (import "x" "0" (func $compare (param i64 i64) (result i64)))
  (import "v" "_" (func $vec_new (result i64)))
  (import "v" "6" (func $vec_push_back (param i64 i64) (result i64)))

  (import "l" "_" (func $put (param i64 i64 i64) (result i64)))
  (import "l" "0" (func $has (param i64 i64) (result i64)))
  (import "l" "1" (func $get (param i64 i64) (result i64)))
  (import "l" "2" (func $del (param i64 i64) (result i64)))

  (func (export "put") (param i64 i64 i64) (result i64)
    (call $put (local.get 0) (local.get 1) (i64.shr_u (local.get 2) (i64.const 32))))

  (func (export "has") (param i64 i64) (result i64)
    (call $has (local.get 0) (i64.shr_u (local.get 1) (i64.const 32))))

  (func (export "get") (param i64 i64) (result i64)
    (call $get (local.get 0) (i64.shr_u (local.get 1) (i64.const 32))))

  (func (export "del") (param i64 i64) (result i64)
    (call $del (local.get 0) (i64.shr_u (local.get 1) (i64.const 32))))

  (func (export "store") (param i64 i64 i64) (result i64)
    (local $storage i64)
    (local.set $storage (i64.shr_u (local.get 2) (i64.const 32)))
    (drop (call $put (local.get 0) (local.get 1) (local.get $storage)))
    (call $get (local.get 0) (local.get $storage)))

  (func (export "stage_then_remove") (param i64 i64) (result i64)
    (local $stored i64)
    (drop (call $put (local.get 0) (local.get 1) (i64.const 2)))
    (local.set $stored (call $get (local.get 0) (i64.const 2)))
    (drop (call $del (local.get 0) (i64.const 2)))
    (local.get $stored))

  (func (export "stage_then_error") (param i64 i64) (result i64)
    (drop (call $put (local.get 0) (local.get 1) (i64.const 2)))
    (i64.const 0x0000001100000003))

  (func (export "stage_then_trap") (param i64 i64) (result i64)
    (drop (call $put (local.get 0) (local.get 1) (i64.const 2)))
    (unreachable))

  (func (export "address") (param i64) (result i64) (call $address (local.get 0)))
  (func (export "id") (param i64) (result i64) (call $id (local.get 0)))
  (func (export "decode") (param i64) (result i64) (call $decode (local.get 0)))
  (func (export "encode") (param i64) (result i64) (call $encode (local.get 0)))
  (func (export "serialize") (param i64) (result i64) (call $serialize (local.get 0)))
  (func (export "deserialize") (param i64) (result i64) (call $deserialize (local.get 0)))

  (func (export "roundtrip") (param i64) (result i64)
    (call $encode (call $decode (local.get 0))))

  (func (export "restore") (param i64) (result i64)
    (call $id (call $deserialize (call $serialize (call $decode (local.get 0))))))

  (func (export "nested") (param i64 i64) (result i64)
    (call $deserialize
      (call $serialize
        (call $vec_push_back
          (call $vec_push_back (call $vec_new) (call $decode (local.get 0)))
          (local.get 1)))))

  (func (export "compare") (param i64 i64) (result i64)
    ;; Pack the comparison result as a Soroban I32 Val.
    (i64.or
      (i64.shl (call $compare (local.get 0) (local.get 1)) (i64.const 32))
      (i64.const 5))))
