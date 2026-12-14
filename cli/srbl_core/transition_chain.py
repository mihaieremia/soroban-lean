"""Connect extracted persistent map reads to compatible ordered writes."""
from . import map_builder_transition
from .storage_transition import identifier, render


def matching_slot(writer, reader):
    writes = writer["writes"]
    # Select the last write to this key before checking its type.
    for i in reversed(range(len(writes))):
        w = writes[i]
        if w["durability"] != "persistent":
            continue
        if w["key"][0] != reader["key"][0]:
            return None
        if tuple(w["key"]) != tuple(reader["key"]):
            continue
        ty, value = w["value"]
        if writer.get("format") == "srbl-map-builder-v1":
            return i if writer["record"] == reader["record"] and value else None
        if tuple(ty) == ("map", "soroban_sdk::address::Address", reader["record"]) and value == "empty":
            return i
        return None
    return None


def split_steps(writes):
    lines = ["  unfold initializeLedger at ok"]
    if len(writes) == 2:
        lines.append("  unfold writePair at ok")
    lines.append("  have rest0 := commit_run ok")
    for j in range(len(writes) - 1):
        lines.append(f"  obtain ⟨mid{j}, step{j}, rest{j+1}⟩ := split_write (cell{j} ctx) value{j} rest{j}")
    lines.append(f"  have step{len(writes)-1} := rest{len(writes)-1}")
    return lines


def readback(writes, slot):
    """Prove noninterference for every subsequent write, including other namespaces."""
    lines = [f"  have loaded{slot} := (cell{slot} ctx).set_readback step{slot}"]
    first = writes[slot]
    for j in range(slot + 1, len(writes)):
        later = writes[j]
        lines.extend([f"  have ne{slot}_{j} : (cell{slot} ctx).slot ≠ (cell{j} ctx).slot := by", "    intro eq"])
        if first["durability"] != later["durability"]:
            lines.append("    have impossible := congrArg SorobanLean.Host.Storage.Slot.durability eq")
        else:
            if first["key"][0] != later["key"][0] or first["key"][1] == later["key"][1]:
                raise ValueError("unresolved or overwritten slot")
            key = "SrblTypes.T_" + identifier(first["key"][0].split("::")[-1])
            variant = identifier(first["key"][1])
            other = identifier(later["key"][1])
            lines.extend([f"    have impossible : {key}.v_{variant} = .v_{other} :=",
                          f"      {key}.codec.injective (congrArg SorobanLean.Host.Storage.Slot.key eq)"])
        lines.extend(["    cases impossible",
                      f"  have loaded{slot} := ((cell{j} ctx).set_frame (cell{slot} ctx) ne{slot}_{j} step{j}).trans loaded{slot}"])
    return lines


def final_values(writes):
    slots = []
    for i, item in enumerate(writes):
        later = [w for w in writes[i+1:] if w["durability"] == item["durability"]]
        if any(tuple(item["key"]) == tuple(w["key"]) for w in later):
            continue
        if any(item["key"][0] != w["key"][0] for w in later):
            raise ValueError("cross-codec storage key equality unresolved")
        slots.append(i)
    goals = " ∧\n    ".join(f"(cell{i} ctx).read t = .ok (some value{i})" for i in slots)
    lines = ["", "theorem final_values (ctx : Context) (s t : State)",
             "    (ok : runTx (initializeLedger ctx) s = (.ok (), t)) :", f"    {goals} := by",
             *split_steps(writes)]
    for slot in slots:
        lines.extend(readback(writes, slot))
    terms = [f"loaded{i}" for i in slots]
    lines.append("  exact " + (terms[0] if len(terms) == 1 else "⟨" + ", ".join(terms) + "⟩"))
    return "\n".join(lines) + "\n"


def generate(reader, writers, arg_codec, ret_codec, writer_slots):
    names, sections = [], []
    for i, writer in enumerate(writers):
        slot = matching_slot(writer, reader)
        if slot is None:
            raise ValueError("unmatched readback producer")
        ns = f"Chain{i}"
        if writer.get("format") == "srbl-map-builder-v1":
            names += [ns + "." + law for law in ("populated", "failed_save", "return_populated", "after_guest_write")]
            if "loaded" in writer:
                names += [ns + ".raw_post", ns + ".after_raw_write"]
            sections.append(map_builder_transition.chain(writer, ns, arg_codec, ret_codec,
                                                         *writer_slots[writer["endpoint"]]))
            continue
        names += [ns + "." + law for law in ("after_commit", "after_failure", "return_commit", "return_failure")]
        body = render(writer["writes"], writer["endpoint"].split("::")[0])
        body = body.split("namespace RecordProof.Ledger\n", 1)[1].split("end RecordProof.Ledger")[0]
        writes = writer["writes"]
        proof = "\n".join(split_steps(writes) + readback(writes, slot))
        sections.append(f"""
namespace {ns}
{body}
open SorobanLean.Host
theorem after_commit (ctx : Context) (s t : State) (owner : StellarAsset.Address)
    (ok : runTx (initializeLedger ctx) s = (.ok (), t)) :
    readLedger ctx t owner = .ok (.ok none) := by
{proof}
  exact read_present ctx t owner value{slot} loaded{slot}

theorem after_failure (ctx : Context) (s t : State) (owner : StellarAsset.Address) (e : HostError)
    (bad : runTx (initializeLedger ctx) s = (.error e, t)) :
    readLedger ctx t owner = readLedger ctx s owner := by
  unfold readLedger
  rw [read_after_failure (outerAccounts ctx) bad]

theorem return_commit (ctx : Context) (s t : State) (owner : StellarAsset.Address)
    (ok : runTx (initializeLedger ctx) s = (.ok (), t))
    (f : GuestAbi.Frame) (arg : Value.Word) (decoded : {arg_codec}.fromGuest f arg = .ok owner) :
    invokeRead ctx t f arg = .returned Value.fromVoid f ∧
      {ret_codec}.fromGuest f Value.fromVoid = .ok none := by
  have enc : GuestAbi.encode f ({ret_codec}.encode none) = .ok (Value.fromVoid, f) := rfl
  obtain ⟨back, ext⟩ := {ret_codec}.guest_roundtrip none enc
  exact ⟨(abi_return ctx t f f arg Value.fromVoid).mpr
    ⟨owner, none, decoded, after_commit ctx s t owner ok, enc, back, ext,
      fun _ later => {ret_codec}.fromGuest_export none enc later⟩, back⟩

theorem return_failure (ctx : Context) (s t : State) (e : HostError)
    (bad : runTx (initializeLedger ctx) s = (.error e, t))
    (f : GuestAbi.Frame) (arg : Value.Word) :
    invokeRead ctx t f arg = invokeRead ctx s f arg := by
  have same : readLedger ctx t = readLedger ctx s :=
    funext fun owner => after_failure ctx s t owner e bad
  unfold invokeRead
  rw [same]
end {ns}
""")
    return names, "\n".join(sections)
