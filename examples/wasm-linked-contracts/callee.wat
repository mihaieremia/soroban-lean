(module
  (@custom "contractenvmetav0" "\00\00\00\00\00\00\00\1e\00\00\00\00")
  (import "d" "_" (func $call (param i64 i64 i64) (result i64)))
  (import "a" "0" (func $require_auth (param i64) (result i64)))
  (import "a" "_" (func $require_for (param i64 i64) (result i64)))
  (import "v" "_" (func $vec_new (result i64)))
  (import "v" "6" (func $vec_push_back (param i64 i64) (result i64)))
  (import "l" "_" (func $put (param i64 i64 i64) (result i64)))
  (import "l" "1" (func $get (param i64 i64) (result i64)))
  (import "x" "1" (func $event (param i64 i64) (result i64)))
  (import "x" "5" (func $fail (param i64) (result i64)))
  (import "b" "9" (func $bytes_push (param i64 i64) (result i64)))

  (func $record (param $value i64)
    (drop (call $put (i64.const 4) (local.get $value) (i64.const 1)))
    (drop (call $event
      (call $vec_push_back (call $vec_new) (i64.const 0x200000004))
      (local.get $value))))

  (func (export "append") (param $value i64) (result i64)
    (local $result i64)
    ;; Append byte 255, and persist and emit the resulting decoded bytes.
    (local.set $result (call $bytes_push (local.get $value) (i64.const 0xff00000004)))
    (call $record (local.get $result))
    (local.get $result))

  (func (export "fail") (param $value i64) (result i64)
    (call $record (local.get $value))
    (call $fail (i64.const 0x2a00000003))) ;; Contract error 42.

  (func (export "trap") (param $value i64) (result i64)
    (call $record (local.get $value))
    unreachable)

  (func (export "bounce") (param $caller i64) (result i64)
    ;; Attempt to invoke "read" on the caller already on the stack.
    (call $call (local.get $caller) (i64.const 0xdea9a90e)
      (call $vec_push_back (call $vec_new) (i64.const 2))))

  (func (export "auth") (param $caller i64) (result i64)
    (call $require_auth (local.get $caller)))

  (func (export "authargs") (param $caller i64) (result i64)
    (call $require_for (local.get $caller)
      (call $vec_push_back (call $vec_new) (i64.const 0x100000004))))

  (func (export "read") (param i64) (result i64)
    (call $get (i64.const 4) (i64.const 1))))
