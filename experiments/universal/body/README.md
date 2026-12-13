# x.3 production getter body

From the repository root, with the locked crates cached, `AENEAS_HOME`
pointing to the pinned nightly and Lean bridge dependencies available,
use a new directory.

```sh
python3 -B experiments/universal/body/check.py --out .srbl/x3-body
python3 -B experiments/universal/body/controls.py .srbl/x3-body
```

[host.rs](host.rs) calls the registry dependency's `VmCallerEnv` method.
The wrapper contains no implementation of the getter. The runner uses
the existing host30 lock on x86_64 Linux. It checks crate files, tool
versions, source origins, the direct call graph, normalized LLBC (only
the two output path options are excluded), original Aeneas output, the
parameterized Lean source, the model and the elaborated theorem types.

## Dependency closure and boundary

* The getter in soroban-env-host 30.0.1 host.rs line 1266 calls
  `with_ledger_info` with the extracted closure at line 1267. The
  wrapper passes its host and mutable caller directly.
* The closure reads `sequence_number` from the extracted `LedgerInfo`.
  It uses the common crate's `U32Val::from` (num.rs line 56),
  `Val::from` (val.rs line 556), `Val::from_u32` (num.rs line 17),
  `Val::from_major_minor_and_tag` and `Val::from_body_and_tag`
  (val.rs lines 760 and 754), and the wrapper conversion back to
  `Val` (num.rs line 12). The `Into::into` dispatch uses Aeneas's
  standard implementation on the extracted `From` dictionaries.
* [pins.json](pins.json) lists structured bodies and direct LLBC calls.
  Trait edges require the pinned generic arguments and dictionaries in the
  full MIR. The field read and callback dispatch are checked by Lean.
* [parameters.py](parameters.py) replaces exactly four external declarations.
  The caller, host and error carriers become arbitrary type parameters,
  and `with_ledger_info` becomes a polymorphic callback runner. No changes
  are made to the extracted getter, closure, conversion bodies or ledger
  fields. Unexpected external declarations or incomplete translations fail.
* `HostGetter.closure_correct` proves that every extracted ledger yields
  exactly the canonical sequence word. `HostGetter.getter_unfold` expresses
  the complete body in terms of any callback runner. The specialization
  `HostGetter.getter_correct` accepts every ledger read result, propagates
  an arbitrary error unchanged and preserves the caller and its identity
  writeback. All generated declarations and all three claims are checked
  with the repository's standard axiom audit.

The callback runner is an explicit dependency. This component cannot
establish availability of the borrow, reachability of ledger states,
diagnostic effects, VM dispatch and fuel transfer, failure rollback or
metering. These obligations remain separate under the
[frozen boundary](../BOUNDARY.md). A successful replay gives no complete
import credit. Controls reject opaque body substitutions and show Lean
rejects replacing the claimed sequence field with the base reserve.
