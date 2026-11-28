import SorobanLean.Host.Keccak256

namespace SorobanLean.Host.Shake

inductive Strength where
  | shake128 | shake256
  deriving DecidableEq, Repr

def Strength.rate : Strength → Nat
  | .shake128 => 168
  | .shake256 => 136

/-- Incremental FIPS 202 XOF output, starting at the first byte of a squeezed block. -/
structure Stream where
  rate : Nat
  state : Keccak256.State
  offset : Nat := 0

def start (strength : Strength) (input : ByteArray) : Stream :=
  ⟨strength.rate, Keccak256.absorbSponge input strength.rate 0x1f, 0⟩

def Stream.next (stream : Stream) : UInt8 × Stream :=
  let stream := if stream.offset = stream.rate then
    { stream with state := Keccak256.permute stream.state, offset := 0 }
  else stream
  let lane := stream.state.toArray[stream.offset / 8]!
  let byte := (lane >>> UInt64.ofNat (8 * (stream.offset % 8))).toUInt8
  (byte, { stream with offset := stream.offset + 1 })

def Stream.take (stream : Stream) (size : Nat) : ByteArray × Stream := Id.run do
  let mut stream := stream
  let mut out := ByteArray.emptyWithCapacity size
  for _ in [:size] do
    let (byte, rest) := stream.next
    out := out.push byte
    stream := rest
  return (out, stream)

def xof (strength : Strength) (input : ByteArray) (size : Nat) : ByteArray :=
  ((start strength input).take size).1

end SorobanLean.Host.Shake
