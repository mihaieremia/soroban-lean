import SorobanLean.Host.RelativeTable

namespace Test.RelativeTable
open SorobanLean.Host Value RelativeTable

private def frame : GuestAbi.Frame := {objects := [.vector []]}
private def absVec : Word := packFields 1 0 75
private def relVec : Word := packFields 0 0 75
private def first := exportWord Meter.defaults Meter.initial frame absVec
private def second := exportWord Meter.defaults first.budget first.frame absVec

example : first.value = .ok relVec := by rfl
example : first.budget.cpu.net = 435 := by rfl
example : first.budget.memory.net = 24 := by rfl
example : second.value = .ok (packFields 2 0 75) := by rfl
example : second.frame.relative = [absVec, absVec] := by rfl
example : second.budget.cpu.net = 870 := by rfl
example : second.budget.memory.net = 48 := by rfl
example : importWord second.frame relVec = .ok absVec := by rfl
example : GuestAbi.admit second.frame (packFields 2 0 75) = .ok (.vector []) := by rfl

-- The raw linear-memory translation and the argument gate are distinct.
example : importWord first.frame (packFields 0 1 75) = .ok absVec := by rfl
example : GuestAbi.admit first.frame (packFields 0 1 75) = .error .invalidValue := by rfl
example : importWord first.frame (packFields 0 0 76) = .error .invalidValue := by rfl
example : importWord first.frame absVec = .error .invalidValue := by rfl
example : importWord frame relVec = .error .invalidValue := by rfl
example : importWord frame (fromU32 123) = .ok (fromU32 123) := by rfl

private def cpuFail := exportWord Meter.defaults ⟨{limit := 434}, {limit := 24}⟩ frame absVec
private def memFail := exportWord Meter.defaults ⟨{limit := 435}, {limit := 23}⟩ frame absVec
example : cpuFail.value = .error (.hostError 7 5) := by rfl
example : cpuFail.frame = frame := by rfl
example : cpuFail.budget.cpu.net = 435 := by rfl
example : cpuFail.budget.memory.net = 0 := by rfl
example : memFail.value = .error (.hostError 7 5) := by rfl
example : memFail.frame = frame := by rfl
example : memFail.budget.cpu.net = 435 := by rfl
example : memFail.budget.memory.net = 24 := by rfl

example : makeRelative (2^31 - 1) 75 = .ok (packFields 0xfffffffe 0 75) := by rfl
example : makeRelative (2^32) 75 = .error (.hostError 8 0) := by rfl
end Test.RelativeTable
#assert_module_standard_axioms
