"""Connect extracted persistent map reads to compatible ordered write pairs."""
from .storage_transition import identifier, render


def matching_slot(writer, reader):
    writes = writer["writes"]
    if len(writes) != 2 or any(w["durability"] != "persistent" or w["key"][0] != reader["key"][0]
                               for w in writes):
        return None
    # Select the last write to this key before checking its type.
    for i in (1, 0):
        w = writes[i]
        if tuple(w["key"]) != tuple(reader["key"]):
            continue
        ty, value = w["value"]
        if tuple(ty) == ("map", "soroban_sdk::address::Address", reader["record"]) and value == "empty":
            return i
        return None
    return None


def generate(reader, writers):
    names, sections = [], []
    for i, writer in enumerate(writers):
        slot = matching_slot(writer, reader)
        if slot is None:
            raise ValueError("unmatched readback producer")
        ns = f"Chain{i}"
        names += [ns + ".after_commit", ns + ".after_failure"]
        body = render(writer["writes"], writer["endpoint"].split("::")[0])
        body = body.split("namespace RecordProof.Ledger\n", 1)[1].split("end RecordProof.Ledger")[0]
        if slot == 1:
            proof = "  have loaded := result.1"
        else:
            key = "T_" + identifier(reader["key"][0].split("::")[-1])
            variant = identifier(reader["key"][1])
            other = identifier(writer["writes"][1]["key"][1])
            proof = f"""  have ne : (cell0 ctx).slot ≠ (cell1 ctx).slot := by
    intro eq
    have impossible : {key}.v_{variant} = .v_{other} :=
      {key}.codec.injective (congrArg SorobanLean.Host.Storage.Slot.key eq)
    cases impossible
  have loaded := result.2 ne"""
        sections.append(f"""
namespace {ns}
{body}
open SorobanLean.Host
theorem after_commit (ctx : Context) (s t : State) (owner : StellarAsset.Address)
    (ok : runTx (initializeLedger ctx) s = (.ok (), t)) :
    readLedger ctx t owner = .ok (.ok none) := by
  have result := read_after_pair (cell0 ctx) value0 (cell1 ctx) value1 ok
{proof}
  exact read_present ctx t owner value{slot} loaded

theorem after_failure (ctx : Context) (s t : State) (owner : StellarAsset.Address) (e : HostError)
    (bad : runTx (initializeLedger ctx) s = (.error e, t)) :
    readLedger ctx t owner = readLedger ctx s owner := by
  unfold readLedger
  rw [read_after_failure (outerAccounts ctx) bad]
end {ns}
""")
    return names, "\n".join(sections)
