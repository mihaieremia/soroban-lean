import SorobanLean.Host.GuestEvents

namespace SorobanLean.SDK.Events

open SorobanLean.Host
open SorobanLean.Host.GuestEvents

/-- SDK `Events::publish` appends one contract event. The host import is `x/1`. -/
abbrev publish := record

theorem publish_spec (buffer : Buffer) (contractId : BitVec 256)
    (topics : List RuntimeVal) (data : RuntimeVal) :
    (publish buffer contractId topics data).toList =
      buffer.toList ++ [⟨contractId, topics, data, false⟩] :=
  record_order buffer contractId topics data

end SorobanLean.SDK.Events
