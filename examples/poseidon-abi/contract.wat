(module
  (@custom "contractenvmetav0" "\00\00\00\00\00\00\00\1e\00\00\00\00")
  (import "c" "p" (func $poseidon (param i64 i64 i64 i64 i64 i64 i64 i64) (result i64)))
  (import "c" "q" (func $poseidon2 (param i64 i64 i64 i64 i64 i64 i64 i64) (result i64)))
  (func (export "poseidon") (param i64 i64 i64 i64 i64 i64 i64 i64) (result i64)
    local.get 0 local.get 1 local.get 2 local.get 3 local.get 4 local.get 5 local.get 6 local.get 7
    call $poseidon)
  (func (export "poseidon2") (param i64 i64 i64 i64 i64 i64 i64 i64) (result i64)
    local.get 0 local.get 1 local.get 2 local.get 3 local.get 4 local.get 5 local.get 6 local.get 7
    call $poseidon2))
