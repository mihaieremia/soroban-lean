import Operands

namespace CallbackOperands
variable {S H C E T : Type}

/-- Refill is attempted even for a pending escalation or signature trap.
    Failure to access the caller, or a failed refill, overrides the pending result. -/
def deliver (o : Ops S H C E T) (host : H) (vm : Option C)
    (pending : Except T Bits) (s : S) : Except T Bits × S :=
  let access := o.try_mut vm s
  match access.1 with
  | .error e => (.error (o.lookupTrap e), access.2)
  | .ok caller =>
    let refill := o.add_fuel_to_vm caller host access.2
    match refill.1 with
    | .error e => (.error (o.hostTrap e), refill.2.2)
    | .ok _ => (pending, refill.2.2)

def process (o : Ops S H C E T) (host : H) (vm : Option C)
    (body : Except E Bits) (s : S) : Except T Bits × S :=
  let aug := o.augment_err_result host body s
  match aug.1 with
  | .error e =>
    let escalated := o.error host (o.code e)
      "escalating error to VM trap from failed host function call: get_ledger_sequence" [] aug.2
    deliver o host vm (.error (o.hostTrap escalated.1)) escalated.2
  | .ok raw =>
    let checked := o.check_env_arg raw host aug.2
    match checked.1 with
    | .error e => (.error (o.hostTrap e), checked.2)
    | .ok value =>
      let marshaled := o.marshal_relative_from_self value host checked.2
      match marshaled.1 with
      | .error trap => (.error trap, marshaled.2)
      | .ok (.i64 bits) => deliver o host vm (.ok bits) marshaled.2
      | .ok .other => deliver o host vm (.error o.badSignature) marshaled.2

def afterGetter (o : Ops S H C E T) (host : H) (vm : Option C)
    (body : Except E Bits) (s : S) : Except T Bits × S :=
  let enabled := o.tracing_enabled host s
  if enabled.1 then
    let traced := o.trace_env_ret host "get_ledger_sequence" body enabled.2
    match traced.1 with
    | .error e => (.error (o.hostTrap e), traced.2)
    | .ok _ => process o host vm body traced.2
  else process o host vm body enabled.2

def afterEntry (o : Ops S H C E T) (host : H) (caller : C) (s : S) : Except T Bits × S :=
  let refund := o.return_fuel_to_host caller host s
  match refund.1 with
  | .error e => (.error (o.hostTrap e), refund.2.2)
  | .ok _ =>
    let charge := o.charge_budget host .dispatchHostFunction none refund.2.2
    match charge.1 with
    | .error e => (.error (o.hostTrap e), charge.2)
    | .ok _ =>
      let outcome := o.get_ledger_sequence host (some refund.2.1) charge.2
      afterGetter o host outcome.2.1 outcome.1 outcome.2.2

def normal (o : Ops S H C E T) (caller : C) (initial : S) : Except T Bits × S :=
  let owner := o.data caller initial
  let host := o.clone owner.1 owner.2
  let enabled := o.tracing_enabled host.1 host.2
  if enabled.1 then
    let traced := o.trace_env_call host.1 "get_ledger_sequence" [] enabled.2
    match traced.1 with
    | .error e => (.error (o.hostTrap e), traced.2)
    | .ok _ => afterEntry o host.1 caller traced.2
  else afterEntry o host.1 caller enabled.2

end CallbackOperands
#assert_module_standard_axioms
