"""Strict extraction of the production empty-argument diagnostic layout."""
import json
import re


def check(ok, label):
    if not ok:
        raise ValueError(label)


def literal(data, path, promoted):
    found = []
    for item in filter(None, data["translated"]["global_decls"]):
        name = [i["Ident"][0] for i in item["item_meta"]["name"] if "Ident" in i]
        if name != path.split("::") or item["item_meta"]["name"][-1].get("Builtin") != ["PromotedConst", promoted]:
            continue
        value = item.get("value") or {}
        if "Value" in value and "Str" in value["Value"][1][0]:
            found.append(value["Value"][1][0]["Str"])
    value, = found
    return value


def project(diag, dispatch, borrow, sources):
    trap = literal(dispatch, "soroban_env_host::vm::dispatch::get_ledger_sequence", 8)
    check(trap == literal(diag, "srbl_failure::escalate", 2), "dispatch fixture mismatch")
    symbol = literal(diag, "soroban_env_host::events::diagnostic::record_err_diagnostics::call_once", 0)
    missing, busy = re.findall(r'\.(?:error|err) "Context" "InternalError" "([^"]+)"', borrow)
    # Restrict the projection to the reviewed expression shapes. Full LLBC and
    # source digests independently freeze surrounding code and cfg selection.
    def match(file, expr):
        compact = lambda s: "".join(re.sub("//[^\n]*", "", s).split())
        check(compact(expr) in compact(sources[file]), file + " diagnostic flow")
    match("vm/dispatch.rs", '''host.error(hosterr.error,
        concat!("escalating error to VM trap from failed host function call: ",
        stringify!($fn_id)), &[]);''')
    match("host/error.rs", ".map_err(|e| host.error(e, msg, &[]))")
    match("host/error.rs", "self.record_err_diagnostics(events_refmut.deref_mut(), error, msg, args);")
    match("host.rs", 'None => Err(self.err(ScErrorType::Context, ScErrorCode::InternalError, "' + missing + '", &[], ))')
    match("events/diagnostic.rs", '''
        let error_sym = SymbolSmall::try_from_str("SYMBOL")?;
        let contract_id = self.get_current_contract_id_opt_internal()?;
        Vec::<InternalDiagnosticArg>::charge_bulk_init_cpy(2, self)?;
        let topics = vec![
            InternalDiagnosticArg::HostVal(error_sym.to_val()),
            InternalDiagnosticArg::HostVal(error.to_val()),
        ];
        let msg = ScVal::String(ScString::from(StringM::try_from(
            self.metered_slice_to_vec(msg.as_bytes())?,
        )?));
        let args: Vec<_> = std::iter::once(InternalDiagnosticArg::XdrVal(msg))
            .chain(args.iter().map(|rv| InternalDiagnosticArg::HostVal(*rv)))
            .metered_collect(self)?;
        let ce = Rc::metered_new(
            InternalDiagnosticEvent { contract_id, topics, args, }, self,
        )?;
        events.record(InternalEvent::Diagnostic(ce), self)
        '''.replace("SYMBOL", symbol))
    match("events/internal.rs", """
        Vec::<(InternalEvent, EventError)>::charge_bulk_init_cpy(1, host)?;
        self.vec.push((e, EventError::FromSuccessfulCall));
    """)
    word = 0
    for ch in symbol.encode():
        check(97 <= ch <= 122, "unsupported symbol alphabet")
        word = word * 64 + ch - 59
    return f"""import DiagnosticFacts
import Delivery
import SorobanLean.Host.SymbolCodec
namespace SorobanUniversal.Sequence.Escalation
open Aeneas.Std
def busyMessage := {json.dumps(busy)}
def missingMessage := {json.dumps(missing)}
def trapMessage := {json.dumps(trap)}
def symbolName := {json.dumps(symbol)}
def symbolWord : BitVec 64 := {word * 256 + 14}
structure DiagnosticEvent where
  contractId : Option (BitVec 256)
  hostValTopics : List (BitVec 64)
  xdrStringArgs : List ByteArray
  fromSuccessfulCall : Bool
def event (id : Option (BitVec 256)) (bits : U64) (msg : String) : DiagnosticEvent :=
  ⟨id, [symbolWord, bits.bv], [msg.toUTF8], true⟩
end SorobanUniversal.Sequence.Escalation
#assert_module_standard_axioms
"""
