import SorobanLean.Host.ScalarField

namespace SorobanLean.Host.Poseidon

open ScalarField (Field)

inductive Error where
  | invalidInput | indexBounds | roundOverflow
  deriving DecidableEq, Repr

abbrev State := List Nat
abbrev Matrix := List State

/-- Poseidon uses a supplied MDS matrix. Poseidon2 uses its fixed external
layer and accepts the internal diagonal minus one. -/
inductive LinearLayer where
  | mds (matrix : Matrix)
  | diagonal (entries : State)

def LinearLayer.width : LinearLayer → Nat
  | .mds matrix => matrix.length
  | .diagonal entries => entries.length

structure Parameters where
  width : Nat
  degree : Nat
  fullRounds : Nat
  partialRounds : Nat
  layer : LinearLayer
  constants : Matrix

def Parameters.isPartial (params : Parameters) (round : Nat) : Bool :=
  let first := params.fullRounds / 2
  first ≤ round && round < first + params.partialRounds

/-- Apply the MDS matrix in row order. The arithmetic uses the scalar modulus. -/
def multiply (field : Field) (matrix : Matrix) (state : State) : State :=
  matrix.map fun row =>
    ((row.zipWith (· * ·) state).foldl (· + ·) 0) % field.modulus

/-- The 4-by-4 block in the host's Poseidon2 external matrix. -/
def externalBlock : Matrix :=
  [[5, 7, 1, 3], [4, 6, 1, 1], [1, 3, 5, 7], [1, 1, 4, 6]]

/-- The block matrix places twice the base block on the diagonal and the base
block elsewhere for widths above four. -/
def externalMatrix (width : Nat) : Matrix :=
  (List.range width).map fun i =>
    (List.range width).map fun j =>
      if width = 2 || width = 3 then
        if i = j then 2 else 1
      else
        let coefficient := externalBlock[i % 4]![j % 4]!
        if width > 4 && i / 4 = j / 4 then 2 * coefficient else coefficient

def supportedExternalWidth (width : Nat) : Bool :=
  [2, 3, 4, 8, 12, 16, 20, 24].contains width

/-- At widths two and three the host uses fixed internal diagonals. -/
def internalDiagonal (entries : State) : State :=
  match entries with
  | [_, _] => [1, 2]
  | [_, _, _] => [1, 1, 2]
  | _ => entries

def internalMultiply (field : Field) (diagonal state : State) : State :=
  let sum := state.foldl (· + ·) 0
  (internalDiagonal diagonal).zipWith
    (fun d x => (sum + d * x) % field.modulus) state

def sbox (field : Field) (value : Nat) : Nat :=
  ScalarField.modPow field.modulus value 5

theorem sbox_spec (field : Field) (value : Nat) :
    sbox field value = value ^ 5 % field.modulus :=
  ScalarField.modPow_spec _ _ _

def addConstants (field : Field) (state constants : State) : Except Error State :=
  if state.length = constants.length then
    .ok (state.zipWith (fun x c => (x + c) % field.modulus) constants)
  else .error .invalidInput

/-- Unlike Poseidon, a Poseidon2 partial round only reads constant zero. -/
def round (field : Field) (layer : LinearLayer) (isPartial : Bool)
    (state constants : State) : Except Error State := do
  match layer with
  | .mds matrix =>
    let shifted ← addConstants field state constants
    let sboxed ← if isPartial then
      match shifted with
      | [] => .error .indexBounds
      | x :: xs => .ok (sbox field x :: xs)
      else .ok (shifted.map (sbox field))
    if matrix.all (fun row => row.length == state.length) then
      .ok (multiply field matrix sboxed)
    else .error .invalidInput
  | .diagonal diag =>
    if isPartial then
      match state, constants with
      | x :: xs, c :: _ => return internalMultiply field diag (sbox field (x + c) :: xs)
      | _, _ => throw .indexBounds
    else
      let shifted ← addConstants field state constants
      return multiply field (externalMatrix diag.length) (shifted.map (sbox field))

def runRounds (field : Field) (params : Parameters) (index : Nat) (state : State) :
    Matrix → Except Error State
  | [] => .ok state
  | constants :: rest => do
    let next ← round field params.layer (params.isPartial index) state constants
    runRounds field params (index + 1) next rest

/-- Validate parameters in host order. Even when no rounds are requested,
Poseidon2 still applies its external matrix. -/
def permute (field : Field) (params : Parameters) (input : List Math.Word) :
    Except Error (List Math.Word) :=
  let total := params.fullRounds + params.partialRounds
  if ¬(params.degree = 5 ∧ params.layer.width = params.width ∧ params.fullRounds % 2 = 0) then
    .error .invalidInput
  else if total ≥ 2^32 then .error .roundOverflow
  else if ¬(params.constants.length = total ∧ input.length = params.width) then .error .invalidInput
  else do
    let state := input.map (ScalarField.residue field)
    let initial ← match params.layer with
      | .mds _ => .ok state
      | .diagonal _ =>
        if supportedExternalWidth params.width then .ok (multiply field (externalMatrix params.width) state)
        else .error .invalidInput
    let output ← runRounds field params 0 initial params.constants
    return output.map (ScalarField.encodeResidue field)

theorem poseidon2_partial_round (field : Field) (diag state tail : State) (x c : Nat) :
    round field (.diagonal diag) true (x :: state) (c :: tail) =
      .ok (internalMultiply field diag ((x + c) ^ 5 % field.modulus :: state)) := by
  simp [round, sbox_spec, Pure.pure, Except.pure]

theorem poseidon2_empty_partial_row (field : Field) (diag state : State) :
    round field (.diagonal diag) true state [] = .error .indexBounds := by
  cases state <;> rfl

theorem poseidon_no_rounds (field : Field) (mds : Matrix) (input : List Math.Word)
    (width : input.length = mds.length) :
    permute field ⟨mds.length, 5, 0, 0, .mds mds, []⟩ input =
      .ok (input.map fun x => ScalarField.encodeResidue field (ScalarField.residue field x)) := by
  simp [permute, LinearLayer.width, width, runRounds, Bind.bind, Except.bind, Pure.pure, Except.pure]

theorem poseidon2_no_rounds (field : Field) (diag : State) (input : List Math.Word)
    (width : input.length = diag.length) (supported : supportedExternalWidth diag.length = true) :
    permute field ⟨diag.length, 5, 0, 0, .diagonal diag, []⟩ input =
      .ok ((multiply field (externalMatrix diag.length) (input.map (ScalarField.residue field))).map
        (ScalarField.encodeResidue field)) := by
  simp [permute, LinearLayer.width, width, runRounds, supported, Bind.bind, Except.bind, Pure.pure, Except.pure]

@[simp] theorem multiply_length (field : Field) (matrix : Matrix) (state : State) :
    (multiply field matrix state).length = matrix.length := by
  simp [multiply]

@[simp] theorem externalMatrix_length (width : Nat) :
    (externalMatrix width).length = width := by
  simp [externalMatrix]

@[simp] theorem internalDiagonal_length (entries : State) :
    (internalDiagonal entries).length = entries.length := by
  match entries with
  | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ => rfl

@[simp] theorem internalMultiply_length (field : Field) (diag state : State) :
    (internalMultiply field diag state).length = min diag.length state.length := by
  simp [internalMultiply, List.length_zipWith]

theorem round_length {field : Field} {layer : LinearLayer} {isPartial : Bool}
    {state constants output : State} (sameWidth : state.length = layer.width)
    (success : round field layer isPartial state constants = .ok output) :
    output.length = layer.width := by
  cases layer with
  | mds matrix =>
    cases shifted : addConstants field state constants with
    | error => simp [round, shifted, Bind.bind, Except.bind] at success
    | ok next =>
      by_cases valid : matrix.all (fun row => row.length == state.length) = true
      · cases isPartial <;> cases next <;>
          simp [round, shifted, valid, Bind.bind, Except.bind] at success <;>
          simp [← success, LinearLayer.width]
      · cases isPartial <;> cases next <;>
          simp [round, shifted, valid, Bind.bind, Except.bind] at success
  | diagonal diag =>
    cases isPartial with
    | true =>
      cases state <;> cases constants <;>
        simp_all [round, LinearLayer.width, Pure.pure, Except.pure]
      rw [← success, internalMultiply_length, List.length_cons, ← sameWidth, Nat.min_self]
    | false =>
      cases shifted : addConstants field state constants with
      | error => simp [round, shifted, Bind.bind, Except.bind] at success
      | ok value =>
        simp [round, shifted, Bind.bind, Except.bind, Pure.pure, Except.pure] at success
        simp [← success, LinearLayer.width]

theorem runRounds_length {field : Field} {params : Parameters} {index : Nat}
    {state output : State} {constants : Matrix} (sameWidth : state.length = params.layer.width)
    (success : runRounds field params index state constants = .ok output) :
    output.length = params.layer.width := by
  induction constants generalizing index state with
  | nil =>
    simp only [runRounds, Except.ok.injEq] at success
    exact success ▸ sameWidth
  | cons constants rest ih =>
    simp only [runRounds, Bind.bind, Except.bind] at success
    split at success
    · contradiction
    · rename_i next step
      exact ih (round_length sameWidth step) success

theorem permute_spec {field : Field} {params : Parameters} {input output : List Math.Word}
    (success : permute field params input = .ok output) :
    output.length = params.width ∧ ∀ value ∈ output, value.toNat < field.modulus := by
  by_cases valid : params.degree = 5 ∧ params.layer.width = params.width ∧
      params.fullRounds % 2 = 0
  · by_cases overflow : params.fullRounds + params.partialRounds ≥ 2^32
    · simp [permute, valid.1, valid.2.1, valid.2.2, overflow] at success
    · by_cases dims : params.constants.length = params.fullRounds + params.partialRounds ∧
          input.length = params.width
      · let state := input.map (ScalarField.residue field)
        have finish (initial : State) (width : initial.length = params.layer.width)
            (finished : (runRounds field params 0 initial params.constants >>= fun out =>
              .ok (out.map (ScalarField.encodeResidue field))) = .ok output) :
            output.length = params.width ∧ ∀ value ∈ output, value.toNat < field.modulus := by
          cases ended : runRounds field params 0 initial params.constants with
          | error => simp [ended, Bind.bind, Except.bind] at finished
          | ok out =>
            simp [ended, Bind.bind, Except.bind] at finished
            subst output
            constructor
            · simpa [valid.2.1] using runRounds_length width ended
            · simp only [List.mem_map]
              rintro value ⟨v, _, rfl⟩
              exact ScalarField.encodeResidue_lt field v
        cases layer : params.layer with
        | mds matrix =>
          have layerWidth : (LinearLayer.mds matrix).width = params.width := layer ▸ valid.2.1
          apply finish state
          · simpa [state, valid.2.1] using dims.2
          · simpa [permute, valid.1, layerWidth, valid.2.2, overflow, dims.1, dims.2, layer,
              state, Bind.bind, Except.bind, Pure.pure, Except.pure] using success
        | diagonal diag =>
          have layerWidth : (LinearLayer.diagonal diag).width = params.width := layer ▸ valid.2.1
          by_cases supported : supportedExternalWidth params.width = true
          · apply finish (multiply field (externalMatrix params.width) state)
            · simp [valid.2.1]
            · simpa [permute, valid.1, layerWidth, valid.2.2, overflow, dims.1, dims.2, layer,
                state, supported, Bind.bind, Except.bind, Pure.pure, Except.pure] using success
          · simp [permute, valid.1, layerWidth, valid.2.2, overflow, dims.1, dims.2, layer,
              supported, Bind.bind, Except.bind] at success
      · simp only [permute, valid, ite_false, overflow, dims, not_false_eq_true, ite_true] at success
        contradiction
  · simp only [permute, valid, not_false_eq_true, ite_true] at success
    contradiction

end SorobanLean.Host.Poseidon
