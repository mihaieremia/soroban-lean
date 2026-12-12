/- Fixed arithmetic specifications, independent of every proof attempt. -/
namespace Exercise

def addition : Prop := ∀ n : Nat, n + 1 = Nat.succ n
def unchanged : Prop := ∀ n : Nat, n + 1 = n

end Exercise
