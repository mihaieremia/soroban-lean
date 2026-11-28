(module
  (@custom "contractenvmetav0" "\00\00\00\00\00\00\00\1e\00\00\00\00")
  (import "a" "0" (func $require_auth (param i64) (result i64)))
  (import "l" "_" (func $put (param i64 i64 i64) (result i64)))
  (import "l" "0" (func $has (param i64 i64) (result i64)))
  (import "l" "1" (func $get (param i64 i64) (result i64)))
  (import "x" "0" (func $compare (param i64 i64) (result i64)))
  (import "x" "5" (func $fail (param i64) (result i64)))

  ;; A U32 Val has its payload in the upper 32 bits and tag 4 in the lower bits.
  (func $unpack (param $word i64) (result i64)
    (if (i32.ne (i32.wrap_i64 (local.get $word)) (i32.const 4))
      (then (drop (call $fail (i64.const 0x2c00000003))) unreachable))
    (i64.shr_u (local.get $word) (i64.const 32)))

  (func $pack (param $amount i64) (result i64)
    (i64.or (i64.shl (local.get $amount) (i64.const 32)) (i64.const 4)))

  (func $check_address (param $address i64)
    (if (i32.ne (i32.and (i32.wrap_i64 (local.get $address)) (i32.const 255)) (i32.const 77))
      (then (drop (call $fail (i64.const 0x2d00000003))) unreachable)))

  (func $balance (export "balance") (param $owner i64) (result i64)
    (call $check_address (local.get $owner))
    (if (result i64) (i64.eq (call $has (local.get $owner) (i64.const 1)) (i64.const 1))
      (then (call $get (local.get $owner) (i64.const 1)))
      (else (i64.const 4))))

  ;; Test setup only. No production issuance policy is modeled by this fixture.
  (func (export "seed") (param $owner i64) (param $amount i64) (result i64)
    (call $check_address (local.get $owner))
    (drop (call $unpack (local.get $amount)))
    (call $put (local.get $owner) (local.get $amount) (i64.const 1)))

  (func (export "transfer") (param $from i64) (param $to i64) (param $amount i64) (result i64)
    (local $units i64) (local $from_balance i64) (local $to_after i64)
    (local.set $units (call $unpack (local.get $amount)))
    (drop (call $require_auth (local.get $from)))
    (local.set $from_balance (call $unpack (call $balance (local.get $from))))
    (if (i64.lt_u (local.get $from_balance) (local.get $units))
      (then (drop (call $fail (i64.const 0x2800000003))) unreachable))
    (if (i64.eqz (call $compare (local.get $from) (local.get $to)))
      (then (return (i64.const 2))))
    (local.set $to_after
      (i64.add (call $unpack (call $balance (local.get $to))) (local.get $units)))
    (if (i64.gt_u (local.get $to_after) (i64.const 0xffffffff))
      (then (drop (call $fail (i64.const 0x2900000003))) unreachable))
    (drop (call $put (local.get $from)
      (call $pack (i64.sub (local.get $from_balance) (local.get $units))) (i64.const 1)))
    (call $put (local.get $to) (call $pack (local.get $to_after)) (i64.const 1))))
