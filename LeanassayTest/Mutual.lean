import Leanassay

namespace MutualTests

mutual
  def leftStep : Nat → Bool
    | 0 => false
    | n + 1 => middleStep n || rightStep n

  def middleStep : Nat → Bool
    | 0 => true
    | n + 1 => leftStep n

  def rightStep : Nat → Bool
    | 0 => false
    | n + 1 => leftStep n
end

theorem throughBoth : rightStep 2 = true := by decide
theorem throughLeft : leftStep 2 = false := by decide

/--
info: theorems, run on the original functions:
  T1 throughBoth: 1/1 all inputs satisfy the hypotheses
  T2 throughLeft: 1/1 all inputs satisfy the hypotheses

mutant                                           T1  T2   verdict
middleStep := fun _ => default                   ✗   ·    killed
middleStep := fun _ => false                     ✗   ·    killed
middleStep := fun _ => true                      ·   ✗    killed
middleStep: 12:16: | n + 1 => leftStep n ↦ true  ·   ✗    killed
middleStep: 12:11: 1 ↦ 0                         ·   ✗    killed

9 mutants: 5 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 4 stillborn, 0 unwired, 0 errors
-/
#guard_msgs in
#assay middleStep using throughBoth throughLeft

end MutualTests
