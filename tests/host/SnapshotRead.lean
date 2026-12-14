import SorobanLean.SDK.SnapshotRead

namespace SnapshotReadTests
open SorobanLean.Host SorobanLean.Host.LedgerState
open SorobanLean.SDK.TypedStorage SorobanLean.SDK.StorageCodecs SorobanLean.SDK.PinnedDispatch.History

def snap (seq ttl val : UInt32) (access : Option Storage.Access := some .readOnly)
    (id : Auth.ContractId := 7) : Snapshot :=
  { ctx := { storage := ⟨id, fun _ => access, 105, 110⟩, source := 4, time := ⟨seq, 200⟩ }
    state := { store := fun _ => some ⟨.u32 val.toBitVec, some ttl⟩
               auth := SourceAccountAuth.State.start 4 ⟨id, "touch", []⟩ []
               contractTtl := fun _ => none
               events := #[] } }

def start := snap 100 110 42 (some .readWrite)
def cell : Cell UInt32 UInt32 := ⟨start.ctx, .persistent, KeyCodec.u32, ValCodec.u32, 0⟩

example : carriesRead cell start (snap 110 110 42) = true := by decide +kernel
example : carriesRead cell start (snap 111 110 42) = false := by decide +kernel
example : carriesRead cell start (snap 111 120 42) = true := by decide +kernel
example : carriesRead cell start (snap 99 110 42) = false := by decide +kernel
example : carriesRead cell start (snap 101 110 43) = false := by decide +kernel
example : carriesRead cell start (snap 101 110 42 none) = false := by decide +kernel
example : carriesRead cell start (snap 101 110 42 (some .readOnly) 8) = false := by decide +kernel
example : carriesRead {cell with d := .temporary} start (snap 111 110 42) = false := by decide +kernel
example : checkBoundaries (A := Unit) cell
    [.boundary start (snap 105 110 42), .boundary (snap 105 110 42) (snap 111 110 42)] = false := by decide +kernel
example : checkBoundaries (A := Unit) cell
    [.boundary start (snap 105 110 42), .boundary (snap 105 110 42) (snap 111 120 42)] = true := by decide +kernel

end SnapshotReadTests
#assert_module_standard_axioms
