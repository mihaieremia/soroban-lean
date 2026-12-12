import FeeExport

namespace FeeExport
open FeeWords

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

def fresh := initial () (fun _ => 0)

-- A feasible fresh invocation. Fees above the amount are capped.
theorem capped :
    invoke pinned fresh (tag 7) (tag 9) =
      some (handle, completed () (fun _ => 0) (tag 0, tag 7)) := by
  unfold fresh
  rw [call _ _ _ _ (tag_byte _) (tag_byte _)]
  rfl

theorem ordered :
    invoke pinned fresh (tag 20) (tag 3) =
      some (handle, completed () (fun _ => 0) (tag 17, tag 3)) := by
  unfold fresh
  rw [call _ _ _ _ (tag_byte _) (tag_byte _)]
  rfl

theorem bad_first : invoke pinned fresh 0 (tag 9) = none := by rfl
theorem bad_second : invoke pinned fresh (tag 7) 0 = none := by rfl

theorem unsupported_entry : invoke (pinned.set 0x67 0xff) fresh (tag 7) (tag 9) = none := by rfl
theorem no_binding : invoke (pinned.set 0x1e 104) fresh (tag 7) (tag 9) = none := by rfl
theorem no_slot :
    newVector {fresh with vector := some (tag 0, tag 0)} (tag 0) (tag 2) = none := by rfl
theorem overrun :
    newVector fresh (tag (BitVec.ofNat 64 (limit - 15))) (tag 2) = none := by rfl

end FeeExport

#assert_module_standard_axioms
