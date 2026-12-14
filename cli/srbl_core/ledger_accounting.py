"""Reconcile numeric fields against disjoint i128 slots from extracted initializers."""
from . import transition_chain
from .map_builder_transition import binders, initial
from .storage_transition import identifier, render


def matching_cells(init, writer):
    if init["format"] != "srbl-storage-transition-v1" or "loaded" not in writer:
        return None, []
    key = writer["loaded"]
    slot = transition_chain.matching_slot(init, dict(key=key, record=writer["record"]))
    if slot is None:
        return None, []
    last = {}
    for i, write in enumerate(init["writes"]):
        if write["durability"] == "persistent" and write["key"][0] == key[0]:
            last[write["key"][1]] = i
    return slot, [i for i in sorted(last.values()) if init["writes"][i]["value"][0] == "i128"]


def generate(writer, init, index, slots, sums):
    map_index, cells = matching_cells(init, writer)
    if not cells or not sums:
        return [], ""
    ns = f"Initializer{index}"
    args, inputs = binders(writer)
    premise = initial(writer)[0]
    words = " ".join(f"w{i}" for i in range(len(slots)))
    decoding = "\n    ".join(f"(h{i} : {codec}.fromGuest frame w{i} = .ok a{i})"
                             for i, codec in enumerate(slots))
    hs = " ".join(f"h{i}" for i in range(len(slots)))
    record = "T_" + identifier(writer["record"].split("::")[-1])
    key = "T_" + identifier(writer["loaded"][0].split("::")[-1])
    writes = init["writes"]
    source = render(writes, init["endpoint"].split("::")[0])
    body = source.split("namespace RecordProof.Ledger\n")[1].split("end RecordProof.Ledger")[0]
    sections = [f"namespace {ns}\n", body]
    names = []
    for i in cells:
        variant = identifier(writes[i]["key"][1])
        prefix = f"cell{i}"
        steps = transition_chain.split_steps(writes)
        for slot in (map_index, i):
            steps.extend(transition_chain.readback(writes, slot))
        names.extend([f"{ns}.{prefix}_initial", f"{ns}.{prefix}_frame"])
        sections.append(f"""
theorem {prefix}_initial (ctx : Context) (s t : State)
    (ok : runTx (initializeLedger ctx) s = (.ok (), t)) :
    (target ctx).read t = .ok (some []) ∧ ({prefix} ctx).read t = .ok (some value{i}) := by
{chr(10).join(steps)}
  have raw := TypedStorage.outer_of_typed ctx .persistent (cell{map_index} ctx).kc
    (cell{map_index} ctx).key ValCodec.address {record}.codec t loaded{map_index}
  exact ⟨raw, loaded{i}⟩

theorem {prefix}_frame (ctx : Context) (s t : State) (m : CollectionAbi.Entries)
    (saved : runTx ((target ctx).set m) s = (.ok (), t)) :
    ({prefix} ctx).read t = ({prefix} ctx).read s := by
  have distinct : ({prefix} ctx).slot ≠ (target ctx).slot := by
    intro eq
    have impossible : {key}.v_{variant} = .v_{identifier(writer["loaded"][1])} :=
      {key}.codec.injective (congrArg SorobanLean.Host.Storage.Slot.key eq)
    cases impossible
  exact (target ctx).set_frame ({prefix} ctx) distinct (commit_run saved)
""")
        for sum_name in sums:
            field = sum_name.removeprefix("sum_")
            measure = "amount_" + field
            name = f"reconcile_{variant}_{field}"
            names.append(f"{ns}.{name}")
            sections.append(f"""
theorem {name} {args} (ctx : Context) (s t : State)
    (frame : GuestAbi.Frame) ({words} : Value.Word)
    {decoding}
{premise}    (prior : BitVec 128) (read : ({prefix} ctx).read s = .ok (some prior))
    (agrees : prior.toInt = Map.sumBy {measure} xs.val)
    (committed : invokeWrite ctx s frame {words} = .returned Value.fromVoid frame t) :
    ∃ (ys : OrderedMap ValCodec.address {record}) (delta : Int),
      (target ctx).read t = .ok (some (OrderedMap.entries ValCodec.address {record}.codec ys)) ∧
      StoredMap.fieldChange ValCodec.address {record}.codec {measure} xs (pairs {inputs}) = .ok delta ∧
      ({prefix} ctx).read t = .ok (some prior) ∧
      ((∃ current, ({prefix} ctx).read t = .ok (some current) ∧
        current.toInt = Map.sumBy {measure} ys.val) ↔ delta = 0) := by
  obtain ⟨m, _, saved⟩ := (abi_commit {inputs} ctx s frame {words} {hs} t).mp committed
  have same := ({prefix}_frame ctx s t m saved).trans read
  obtain ⟨ys, delta, rows, computed, total, _⟩ :=
    {sum_name} {inputs} ctx s t frame {words} {hs} xs initial committed
  refine ⟨ys, delta, rows, computed, same, ?_⟩
  simp only [same, Except.ok.injEq, Option.some.injEq, exists_eq_left']
  omega
""")
    return names, "\n".join(sections + [f"end {ns}\n"])
