(module
  (@custom "contractenvmetav0" "\00\00\00\00\00\00\00\1e\00\00\00\00")
  (import "x" "2" (func $ledger_version (result i64)))
  (func (export "run") (result i64)
    call $ledger_version))
