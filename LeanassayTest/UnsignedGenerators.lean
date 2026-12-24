import Leanassay

open Plausible

attribute [local instance] Leanassay.uint8Arbitrary Leanassay.uint16Arbitrary
  Leanassay.uint32Arbitrary Leanassay.uint64Arbitrary Leanassay.bitVecArbitrary

private def draws [SampleableExt α] (toNat : α → Nat) : List Nat := Id.run do
  let mut rng := mkStdGen 0
  let mut values := []
  for _ in [0:256] do
    match (StateT.run (Leanassay.sample α) ⟨rng⟩).run ⟨0⟩ with
    | .ok (value, next) =>
      values := toNat value :: values
      rng := next.down
    | .error _ => return []
  return values

private def coversBoundaries (bits : Nat) (values : List Nat) : Bool :=
  let maxValue := 2 ^ bits - 1
  let half := 2 ^ (bits - 1)
  let boundaries := [0, 1, half - 1, half, maxValue - 1, maxValue]
  boundaries.all values.contains && values.any (fun n => !boundaries.contains n) &&
    values.all (· ≤ maxValue)

/-- info: [true, true, true, true, true, true] -/
#guard_msgs in
#eval [coversBoundaries 8 (draws UInt8.toNat),
  coversBoundaries 16 (draws UInt16.toNat),
  coversBoundaries 32 (draws UInt32.toNat),
  coversBoundaries 64 (draws UInt64.toNat),
  coversBoundaries 65 (draws (BitVec.toNat (w := 65))),
  draws (BitVec.toNat (w := 0)) == List.replicate 256 0]
