"""Check trusted fee and storage TypedDrafts.lean.in against independent Lean projections."""
from argparse import ArgumentParser
from pathlib import Path
import subprocess

FEE = """
example (Error : Type) (run : UInt32 → UInt32 → Except Error (UInt32 × UInt32))
    (h : Draft1 Error run) (amount fee : UInt32) :
    ∃ a b, run amount fee = .ok (a, b) ∧ a.toNat + b.toNat = amount.toNat ∧
      b.toNat = min amount.toNat fee.toNat :=
  h.success amount fee
"""

STORAGE = """
variable (S E A : Type) (slot : S → Option (Option UInt32))
    (get : S → S × Except E (Option UInt32)) (put : S → UInt32 → S × Except E Unit)
    (send : S → A → UInt32 → S × Except E Unit) (empty : S)

example (h : Draft1 S E slot get put) (s t : S) (n : UInt32) (ok : put s n = (t, .ok ())) :
    slot t = some (some n) ∧ (get t).2 = .ok (some n) := h.success s t n ok

example (h : Draft2 S E slot get put A send empty) (s : S) (a : A) (n : UInt32)
    (wf : slot s ≠ none) : slot (send s a n).1 ≠ none := h.preserve_announce s a n wf
"""


def check(text, *, reject=False):
    result = subprocess.run(["lean", "--stdin"], input=text, capture_output=True, text=True, timeout=60)
    if result.returncode != int(reject) or (reject and "error" not in result.stdout):
        raise SystemExit(result.stdout + result.stderr or "unexpected acceptance")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("fee", type=Path)
    parser.add_argument("storage", type=Path)
    args = parser.parse_args()
    fee, storage = args.fee.read_text(), args.storage.read_text()
    check(fee + FEE)
    check(storage + STORAGE)
    for name, text, consumer in [
        ("binder", fee.replace("split : UInt32", "split : UInt64"), FEE),
        ("ignored result", fee.replace("∀ amount requested, ∃ net charged, split amount requested = .ok (net, charged)",
                                       "∀ amount requested : UInt32, ∃ net charged : UInt32, True"), FEE),
        ("impossible premise", fee.replace("success : ∀", "success : False → ∀"), FEE),
        ("omitted transition", "\n".join(line for line in storage.splitlines()
                                        if "preserve_announce" not in line), STORAGE),
    ]:
        check(text)  # Mutations must elaborate in isolation.
        check(text + consumer, reject=True)
        print(f"Rejected {name}")


if __name__ == "__main__":
    main()
