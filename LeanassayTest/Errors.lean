import Leanassay
import Examples.Forms.Prefixed
import Examples.Forms.PropDef
import Examples.Forms.Quantifiers

opaque opaqueTarget : Nat → Nat := fun n => n

def lonelyFn (n : Nat) : Nat := n + 1
def lonelyFnB (n : Nat) : Nat := n + 2

/--
error: `Forms.Prefixed.double.spec` is a theorem, not a function definition; pass the function to `#assay` and list theorems after `using`
-/
#guard_msgs in
#assay Forms.Prefixed.double.spec

/--
error: `Forms.Quantifiers.Lane` is an inductive type, not a function definition; pass a `def` function to `#assay`
-/
#guard_msgs in
#assay Forms.Quantifiers.Lane

/--
error: `Forms.Quantifiers.Lane.first` is a constructor, not a function definition; pass a `def` function to `#assay`
-/
#guard_msgs in
#assay Forms.Quantifiers.Lane.first

/--
error: `opaqueTarget` is an opaque declaration, not a function definition; pass a `def` function to `#assay`
-/
#guard_msgs in
#assay opaqueTarget

/--
error: `Forms.Prefixed.double` after `using` is not a theorem (`Nat → Nat` is not a proposition); pass theorem names after `using`
-/
#guard_msgs in
#assay Forms.Prefixed.double using Forms.Prefixed.double

/--
error: `Forms.ClampInRange` after `using` is not a theorem (`Prop` is not a proposition); pass theorem names after `using`
-/
#guard_msgs in
#assay Forms.clampU8 using Forms.ClampInRange

/--
error: no theorem mentions `lonelyFn`
-/
#guard_msgs in
#assay lonelyFn

/--
error: no theorem mentions `lonelyFn`, `lonelyFnB`
-/
#guard_msgs in
#assay lonelyFn lonelyFnB
