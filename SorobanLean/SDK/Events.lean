import SorobanLean.Host.Events

namespace SorobanLean.SDK.Events

open SorobanLean.Host
open SorobanLean.Host.Events

/-- SDK `Events::publish` appends one contract event. -/
abbrev publish := record

theorem publish_spec (buffer : Buffer) (contractId : BitVec 256)
    (topics : List RuntimeVal) (data : RuntimeVal) :
    (publish buffer contractId topics data).toList =
      buffer.toList ++ [⟨contractId, topics, data, false, true⟩] :=
  record_order buffer contractId topics data

end SorobanLean.SDK.Events
