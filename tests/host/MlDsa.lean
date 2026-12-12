import SorobanLean.Host.MlDsa

open SorobanLean.Host.MlDsa

example : (keySize .dsa44, sigSize .dsa44) = (1312,2420) := rfl
example : (keySize .dsa65, sigSize .dsa65) = (1952,3309) := rfl
example : (keySize .dsa87, sigSize .dsa87) = (2592,4627) := rfl

/-- See mldsa_vectors.py for the offline Wycheproof runner. -/
def main (paths : List String) : IO Unit := do
  if paths.isEmpty then throw (IO.userError "expected case directories")
  for path in paths do
    let dir : System.FilePath := path
    let variant ← IO.FS.readFile (dir / "variant")
    let v ← match variant with
      | "44" => pure Variant.dsa44
      | "65" => pure Variant.dsa65
      | "87" => pure Variant.dsa87
      | _ => throw (IO.userError "invalid variant")
    let pk ← IO.FS.readBinFile (dir / "pk")
    let msg ← IO.FS.readBinFile (dir / "msg")
    let sig ← IO.FS.readBinFile (dir / "sig")
    let ctx ← IO.FS.readBinFile (dir / "ctx")
    let expected ← IO.FS.readFile (dir / "expected")
    let actual := match verify v pk msg sig ctx with
      | some (.ok ()) => "valid"
      | some (.error (.hostError 5 2)) => "invalid"
      | _ => "no result"
    if expected != actual then throw (IO.userError s!"{path}: expected {expected}, got {actual}")
    if actual == "valid" && (verify v pk msg sig ctx 0).isSome then
      throw (IO.userError s!"{path}: exhausted sampling returned a result")
  IO.println s!"ML-DSA passed {paths.length} cases"

#assert_module_standard_axioms
