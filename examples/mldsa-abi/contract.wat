(module
  (@custom "contractenvmetav0" "\00\00\00\00\00\00\00\1e\00\00\00\00")
  (import "c" "A" (func $mldsa44 (param i64 i64 i64 i64) (result i64)))
  (import "c" "B" (func $mldsa65 (param i64 i64 i64 i64) (result i64)))
  (import "c" "C" (func $mldsa87 (param i64 i64 i64 i64) (result i64)))

  (func (export "mldsa44") (param i64 i64 i64 i64) (result i64)
    (call $mldsa44 (local.get 0) (local.get 1) (local.get 2) (local.get 3)))
  (func (export "mldsa65") (param i64 i64 i64 i64) (result i64)
    (call $mldsa65 (local.get 0) (local.get 1) (local.get 2) (local.get 3)))
  (func (export "mldsa87") (param i64 i64 i64 i64) (result i64)
    (call $mldsa87 (local.get 0) (local.get 1) (local.get 2) (local.get 3)))
)
