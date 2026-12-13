import SorobanLean.Host.MemoryAbi

namespace MemoryAbiTests
open SorobanLean.Host MemoryAbi

def a := "a".toUTF8
def b := "b".toUTF8
def dataBytes : ByteArray := ⟨#[65,66,67]⟩
def zeros : ByteArray := ⟨Array.replicate 24 0⟩

-- Error precedence follows get_mem_fn_args, object checks, get_memory.
example : bytesNew .nonVm 0 0 = .error (.hostError 1 7) := by rfl
example : bytesNew .missing 0 0 = .error (.hostError 1 3) := by rfl
example : copyTo .missing a 2 0 1 = (.missing, .error (.hostError 4 1)) := by rfl
example : copyTo .nonVm a 2 0 1 = (.nonVm, .error (.hostError 1 7)) := by rfl
example : copyFrom .missing a 4294967295 0 1 = .error (.hostError 8 0) := by rfl
example : copyFrom (.active b) a 3 0 1 = .ok ⟨#[97,0,0,98]⟩ := by rfl
example : copyTo (.active dataBytes) a 0 2 1 = (.active ⟨#[65,66,97]⟩, .ok ()) := by rfl
example : stringNew (.active dataBytes) 3 0 = .ok ⟨#[]⟩ := by rfl
example : symbolNew (.active zeros) 0 1 = .error (.hostError 8 2) := by rfl
example : vecNew .missing {} 4294967295 1 = .error (.hostError 8 0) := by rfl
example : vecNew .missing {} 0 536870912 = .error (.hostError 8 0) := by rfl
example : (vecUnpack .missing {} [] 0 1).result = .error (.hostError 4 9) := by rfl

def table : GuestAbi.Frame := { objects := [.bytes a] }
def absolute := Value.packFields 1 0 72
def relative := Value.packFields 0 0 72
def second := Value.packFields 2 0 72
def values := [absolute, Value.fromU32 7, absolute]
def wrote := vecUnpack (.active zeros) table values 0 3
example : wrote.frame = .active (wordBytes [relative, Value.fromU32 7, second]) := by rfl
example : wrote.table.relative = [absolute, absolute] := by rfl
example : vecNew wrote.frame wrote.table 0 3 = .ok values := by rfl
example : vecNew wrote.frame table 0 3 = .error .invalidValue := by rfl

-- Preflight is atomic. A conversion trap after one word keeps that word,
-- its handle, and every original byte beyond the completed prefix.
def initial : ByteArray := ⟨Array.replicate 16 255⟩
def malformed := [absolute, relative]
def preflight := vecUnpack (.active initial) table malformed 1 2
example : preflight.frame = .active initial := by rfl
example : preflight.table.relative = [] := by rfl
example : preflight.result = .error (.hostError 1 1) := by rfl
def partialWrite := vecUnpack (.active initial) table malformed 0 2
example : partialWrite.frame = .active (wordBytes [relative, 0xffffffffffffffff]) := by rfl
example : partialWrite.table.relative = [absolute] := by rfl
example : partialWrite.result = .error (.hostError 2 7) := by rfl

def names : ByteArray := ⟨#[16,0,0,0,1,0,0,0,17,0,0,0,1,0,0,0,97,98]⟩
def stored := names ++ wordBytes [Value.fromVoid, Value.fromU32 19]
example : symbolIndex (.active names) b 0 2 = .ok 1 := by rfl
example : denseNew (.active stored) {} 0 18 2 =
    .ok [(a,Value.fromVoid),(b,Value.fromU32 19)] := by rfl
example : sparseNew (.active stored) {} 0 18 2 = .ok [(b,Value.fromU32 19)] := by rfl
example : (sparseUnpack (.active names) {} [(b,Value.fromU32 19)] 0 0 2).frame =
    .active (wordBytes [Value.fromVoid, Value.fromU32 19] ++ "ab".toUTF8) := by rfl
example : (denseUnpack (.active names) table [(a,absolute),(b,absolute)] 0 0 2).frame =
    .active (wordBytes [relative, second] ++ "ab".toUTF8) := by rfl

-- A first mismatch precedes a later malformed descriptor.
def malformedNames : ByteArray := ⟨#[8,0,0,0,1,0,0,0,97]⟩
example : symbolIndex (.active malformedNames) a 0 2 = .error (.hostError 1 1) := by rfl
example : symbolIndex (.active names) a 0 2 = .ok 0 := by rfl
example : symbolIndex (.active names) dataBytes 0 2 = .error (.hostError 8 3) := by rfl
example : (denseUnpack (.active malformedNames) {} [(b,0),("c".toUTF8,1)] 0 0 2).result =
    .error (.hostError 4 2) := by rfl
example : (sparseUnpack (.active malformedNames) {} [] 0 0 2).result =
    .error (.hostError 1 1) := by rfl
example : (denseUnpack .missing {} [] 0 0 1).result = .error (.hostError 1 3) := by rfl
example : (denseUnpack (.active names) {} [] 0 0 1).result = .error (.hostError 4 9) := by rfl

-- Duplicate sparse keys precede the second malformed immediate. Dense
-- construction checks all values before testing key order.
def duplicate : ByteArray := ⟨#[16,0,0,0,1,0,0,0,16,0,0,0,1,0,0,0,97]⟩
def badData := duplicate ++ wordBytes [Value.fromVoid, 15]
example : sparseNew (.active badData) {} 0 17 2 = .error (.hostError 4 2) := by rfl
example : denseNew (.active badData) {} 0 17 2 = .error .invalidValue := by rfl

end MemoryAbiTests
#assert_module_standard_axioms
