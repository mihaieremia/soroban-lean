import SorobanLean.Host.CollectionAbi

open SorobanLean.Host CollectionAbi
namespace CollectionAbiTests

def key : RuntimeVal := .vector [.bool true, .u32 4]
def k2 : RuntimeVal := .vector [.bool true, .u32 5]
def nested : RuntimeVal := .map [(key, .symbol "ok".toUTF8)]
def entries : Entries := [(.i32 0xffffffff, .bool true), (key, .void), (nested, .u32 17)]

#guard (mapPut entries k2 (.u64 9)).toOption ==
  some [(.i32 0xffffffff, .bool true), (key, .void), (k2, .u64 9), (nested, .u32 17)]
#guard (mapPut entries key (.u64 9)).toOption ==
  some [(.i32 0xffffffff, .bool true), (key, .u64 9), (nested, .u32 17)]
#guard (mapGet entries key).toOption == some .void
#guard (mapGet entries nested).toOption == some (.u32 17)
#guard (mapHas entries key).toOption == some true
#guard (mapHas entries k2).toOption == some false
#guard (mapDel entries key).toOption == some [(.i32 0xffffffff, .bool true), (nested, .u32 17)]
#guard match mapDel entries k2 with | .error .missingValue => true | _ => false
#guard match mapGet entries k2 with | .error .missingValue => true | _ => false

def xs : List RuntimeVal := [.i32 0xffffffff, .i32 1, key, key, key, k2]
#guard (vecFirstIndexOf xs key).toOption == some (.u32 2)
#guard (vecLastIndexOf xs key).toOption == some (.u32 4)
#guard (vecFirstIndexOf xs nested).toOption == some .void
#guard (vecLastIndexOf [] .void).toOption == some .void
-- Pre-Rust-1.82 midpoint selection, including duplicates.
#guard (vecBinarySearch xs key).toOption == some 0x100000003
#guard (vecBinarySearch xs (.i32 0xffffffff)).toOption == some 0x100000000
#guard (vecBinarySearch xs (.i32 0)).toOption == some 1
#guard (vecBinarySearch xs (.u32 1)).toOption == some 0
#guard (vecBinarySearch xs nested).toOption == some 6
#guard (vecBinarySearch [] key).toOption == some 0

end CollectionAbiTests
