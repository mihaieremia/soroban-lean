(module
  (@custom "contractenvmetav0" "\00\00\00\00\00\00\00\1e\00\00\00\00")
  (import "a" "9" (func $visible (result i64)))
  (import "a" "a" (func $delegate (param i64) (result i64)))
  (import "v" "1" (func $get (param i64 i64) (result i64)))
  (import "v" "3" (func $len (param i64) (result i64)))
  (import "x" "0" (func $compare (param i64 i64) (result i64)))

  (func $assert (param $condition i32)
    (if (i32.eqz (local.get $condition)) (then unreachable)))

  (func $empty
    (call $assert (i64.eq (call $len (call $visible)) (i64.const 4))))

  (func $singleton (param $signer i64)
    (local $signers i64)
    (local.set $signers (call $visible))
    (call $assert (i64.eq (call $len (local.get $signers)) (i64.const 0x100000004)))
    (call $assert (i64.eqz
      (call $compare (call $get (local.get $signers) (i64.const 4)) (local.get $signer)))))

  ;; The fixture signature is a vector of a U32 mode and its expected inputs.
  ;; The low tag 4 encodes U32, and the high 32 bits hold its value.
  (func (export "__check_auth") (param $payload i64) (param $signature i64) (param $context i64)
      (result i64)
    (local $mode i64)
    (local $signer i64)
    (local.set $mode (call $get (local.get $signature) (i64.const 4)))
    (block $done
      (if (i64.eq (local.get $mode) (i64.const 4))
        (then (call $empty) (br $done)))
      (if (i64.eq (local.get $mode) (i64.const 0x400000004))
        (then unreachable))
      (if (i64.eq (local.get $mode) (i64.const 0x500000004))
        (then
          (call $assert (i64.eqz
            (call $compare (local.get $payload)
              (call $get (local.get $signature) (i64.const 0x100000004)))))
          (call $assert (i64.eqz
            (call $compare (local.get $context)
              (call $get (local.get $signature) (i64.const 0x200000004)))))
          (call $empty)
          (br $done)))
      (local.set $signer (call $get (local.get $signature) (i64.const 0x100000004)))
      (if (i64.eq (local.get $mode) (i64.const 0x300000004))
        (then (drop (call $delegate (local.get $signer))) (br $done)))
      (call $singleton (local.get $signer))
      (drop (call $delegate (local.get $signer)))
      (call $singleton (local.get $signer))
      (if (i64.eq (local.get $mode) (i64.const 0x200000004))
        (then (drop (call $delegate (local.get $signer))))))
    (i64.const 2))

  (func (export "visible") (result i64) (call $visible))
  (func (export "delegate") (param $signer i64) (result i64)
    (call $delegate (local.get $signer))))
