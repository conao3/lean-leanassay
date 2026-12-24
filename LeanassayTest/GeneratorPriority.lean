import Examples.Forms.GeneratorPriority
import Leanassay

/-!
A user's `Arbitrary` instance at the default priority wins over the boundary generators, also inside
a structure, in whichever order the files are imported; types without one get the boundary
generators, and `#assay` leaves plausible's instances in place afterwards.
-/

/--
info: theorems, run on the original functions:
  T1 isSeven_direct: 1000/1000 random inputs satisfy the hypotheses
  T2 isSeven_field: 1000/1000 random inputs satisfy the hypotheses
  T3 isFive_eq: 1000/1000 random inputs satisfy the hypotheses
  T4 isLargest_direct: 120/1000 random inputs satisfy the hypotheses
  T5 isLargest_field: 120/1000 random inputs satisfy the hypotheses
  T6 isLargest_wide: 121/1000 random inputs satisfy the hypotheses

mutant                            T1  T2  T3  T4  T5  T6   verdict
isSeven := fun _ => default       ✗   ✗   -   -   -   -    killed
isSeven := fun _ => false         ✗   ✗   -   -   -   -    killed
isSeven: 19:37: == ↦ !=           ✗   ✗   -   -   -   -    killed
isSeven: 19:40: 7 ↦ 8             ✗   ✗   -   -   -   -    killed
isSeven: 19:40: 7 ↦ 6             ✗   ✗   -   -   -   -    killed
isFive := fun _ => default        -   -   ✗   -   -   -    killed
isFive := fun _ => false          -   -   ✗   -   -   -    killed
isFive: 28:39: == ↦ !=            -   -   ✗   -   -   -    killed
isFive: 28:42: 5 ↦ 6              -   -   ✗   -   -   -    killed
isFive: 28:42: 5 ↦ 4              -   -   ✗   -   -   -    killed
isLargest := fun _ => default     -   -   -   ✗   ✗   ✗    killed
isLargest := fun _ => false       -   -   -   ✗   ✗   ✗    killed
isLargest: 34:40: == ↦ !=         -   -   -   ✗   ✗   ✗    killed
isLargest: 34:43: 0xFFFF ↦ 65536  -   -   -   ✗   ✗   ✗    killed
isLargest: 34:43: 0xFFFF ↦ 65534  -   -   -   ✗   ✗   ✗    killed

18 mutants: 15 killed, 0 holes, 0 untested, 3 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
-/
#guard_msgs in
#assay Forms.GeneratorPriority.isSeven Forms.GeneratorPriority.isFive Forms.GeneratorPriority.isLargest

/-- info: Plausible.UInt16.Arbitrary -/
#guard_msgs in
#synth Plausible.Arbitrary UInt16

-- The instances that `#assay` derives stay in the file, and a second `#assay` doesn't derive them
-- again.
open Lean Meta in
def frameInstances : CoreM Nat := do
  let names := (instanceExtension.getState (← getEnv)).instanceNames.toList.map (·.1)
  return (← names.filterM fun n => do
    return (← getConstInfo n).type.getUsedConstants.contains ``Forms.GeneratorPriority.Frame).length

/-- info: 5 -/
#guard_msgs in
#eval frameInstances

/--
info: theorems, run on the original functions:
  T1 isSeven_field: 1000/1000 random inputs satisfy the hypotheses

mutant                       T1   verdict
isSeven := fun _ => default  ✗    killed
isSeven := fun _ => false    ✗    killed
isSeven: 19:37: == ↦ !=      ✗    killed
isSeven: 19:40: 7 ↦ 8        ✗    killed
isSeven: 19:40: 7 ↦ 6        ✗    killed

6 mutants: 5 killed, 0 holes, 0 untested, 1 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
-/
#guard_msgs in
#assay Forms.GeneratorPriority.isSeven using Forms.GeneratorPriority.isSeven_field

/-- info: 5 -/
#guard_msgs in
#eval frameInstances
