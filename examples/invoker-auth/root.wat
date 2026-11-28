(module
  (@custom "contractenvmetav0" "\00\00\00\00\00\00\00\1e\00\00\00\00")
  (import "a" "3" (func $authorize (param i64) (result i64)))
  (import "b" "j" (func $symbol_new (param i64 i64) (result i64)))
  (import "d" "_" (func $call (param i64 i64 i64) (result i64)))
  (import "d" "0" (func $try_call (param i64 i64 i64) (result i64)))
  (import "m" "_" (func $map_new (result i64)))
  (import "m" "0" (func $map_put (param i64 i64 i64) (result i64)))
  (import "v" "_" (func $vec_new (result i64)))
  (import "v" "6" (func $push (param i64 i64) (result i64)))
  (import "x" "7" (func $self (result i64)))
  (memory (export "memory") 1)
  (data (i32.const 0) "sub_invocations")

  (func $one (param $value i64) (result i64)
    (call $push (call $vec_new) (local.get $value)))

  (func $pair (param $first i64) (param $second i64) (result i64)
    (call $push (call $one (local.get $first)) (local.get $second)))

  (func $args (param $target i64) (param $method i64) (param $value i64) (result i64)
    (call $push
      (call $push (call $pair (local.get $target) (local.get $method)) (call $self))
      (local.get $value)))

  (func $entry (param $target i64) (param $method i64) (param $args i64)
      (param $children i64) (result i64)
    (local $context i64)
    (local $payload i64)
    (local.set $context
      (call $map_put
        (call $map_put
          (call $map_put (call $map_new) (i64.const 0x9b7b380e) (local.get $args))
          (i64.const 0xa34cf9de6a390e) (local.get $target))
        (i64.const 0x2bcc1ce6caa0e) (local.get $method)))
    ;; SDK ContractAuthorizationContext fields above are args, contract and fn_name.
    (local.set $payload
      (call $map_put
        (call $map_put (call $map_new) (i64.const 0x28d33e6af790e) (local.get $context))
        (call $symbol_new (i64.const 4) (i64.const 0xf00000004))
        (local.get $children)))
    ;; An InvokerContractAuthEntry::Contract is a vector with the variant and its payload.
    (call $pair (i64.const 0x3b4cf9de6a390e) (local.get $payload)))

  (func $grant (param $target i64) (param $method i64) (param $args i64) (param $twice i32)
    (local $entry i64)
    (local.set $entry (call $entry (local.get $target) (local.get $method) (local.get $args)
      (call $vec_new)))
    (drop (call $authorize
      (if (result i64) (local.get $twice)
        (then (call $pair (local.get $entry) (local.get $entry)))
        (else (call $one (local.get $entry)))))))

  (func $dispatch (param $relay i64) (param $target i64) (param $method i64) (param $actual i64)
      (result i64)
    (call $call (local.get $relay) (i64.const 0xa6ee359b9a2d0e)
      (call $args (local.get $target) (local.get $method) (local.get $actual))))

  (func (export "missing") (param $relay i64) (param $target i64) (param $actual i64) (result i64)
    (call $dispatch (local.get $relay) (local.get $target) (i64.const 0xc6a9ab0e) (local.get $actual)))

  (func (export "grant") (param $relay i64) (param $target i64) (param $method i64)
      (param $actual i64) (param $signed i64) (result i64)
    (call $grant (local.get $target) (local.get $method)
      (call $pair (call $self) (local.get $signed)) (i32.const 0))
    (call $dispatch (local.get $relay) (local.get $target) (local.get $method) (local.get $actual)))

  (func (export "double") (param $relay i64) (param $target i64) (param $amount i64) (result i64)
    (call $grant (local.get $target) (i64.const 0xa74ea7c6a0e)
      (call $pair (call $self) (local.get $amount)) (i32.const 1))
    (call $dispatch (local.get $relay) (local.get $target) (i64.const 0xa74ea7c6a0e) (local.get $amount)))

  (func (export "project") (param $relay i64) (param $target i64) (param $actual i64)
      (param $signed i64) (result i64)
    (call $grant (local.get $target) (i64.const 0x35df4beaa390e)
      (call $one (local.get $signed)) (i32.const 0))
    (call $dispatch (local.get $relay) (local.get $target) (i64.const 0x35df4beaa390e) (local.get $actual)))

  (func (export "twice") (param $relay i64) (param $target i64) (param $amount i64) (result i64)
    (call $grant (local.get $target) (i64.const 0xc6a9ab0e)
      (call $pair (call $self) (local.get $amount)) (i32.const 0))
    (call $pair
      (call $dispatch (local.get $relay) (local.get $target) (i64.const 0xc6a9ab0e) (local.get $amount))
      (call $try_call (local.get $relay) (i64.const 0xa6ee359b9a2d0e)
        (call $args (local.get $target) (i64.const 0xc6a9ab0e) (local.get $amount)))))

  (func (export "retry") (param $relay i64) (param $target i64) (param $amount i64)
      (param $probe i64) (param $method i64) (result i64)
    (call $grant (local.get $target) (i64.const 0xc6a9ab0e)
      (call $pair (call $self) (local.get $amount)) (i32.const 0))
    (call $pair
      (call $try_call (local.get $probe) (local.get $method) (call $vec_new))
      (call $try_call (local.get $relay) (i64.const 0xa6ee359b9a2d0e)
        (call $args (local.get $target) (i64.const 0xc6a9ab0e) (local.get $amount)))))

  (func (export "innertry") (param $relay i64) (param $target i64) (param $amount i64) (result i64)
    (call $grant (local.get $target) (i64.const 0xd77d2fae6bb10e)
      (call $one (local.get $amount)) (i32.const 0))
    (call $call (local.get $relay) (i64.const 0xbb3ceadf9dfe0e)
      (call $push (call $pair (local.get $target) (call $self)) (local.get $amount))))

  (func (export "tree") (param $relay i64) (param $branch i64) (param $target i64)
      (param $amount i64) (param $signed i64) (result i64)
    (local $child i64)
    (local $branch_args i64)
    (local.set $child (call $entry (local.get $target) (i64.const 0xc6a9ab0e)
      (call $pair (call $self) (local.get $signed)) (call $vec_new)))
    (local.set $branch_args
      (call $push (call $pair (local.get $target) (call $self)) (local.get $amount)))
    (drop (call $authorize (call $one
      (call $entry (local.get $branch) (i64.const 0xe77aaac6a9ab0e)
        (local.get $branch_args) (call $one (local.get $child))))))
    (call $call (local.get $relay) (i64.const 0x9f79b3a2d0e)
      (call $push
        (call $push (call $pair (local.get $branch) (local.get $target)) (call $self))
        (local.get $amount))))

  (func (export "badgrant") (param $entry i64) (result i64)
    (call $authorize (call $one (local.get $entry))))
)
