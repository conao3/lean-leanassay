import Leanassay
import Examples.Forms.Unsigned

/--
info: theorems, run on the original functions:
  T1 step32_adds_one: 1000/1000 random inputs satisfy the hypotheses
  T2 step64_adds_one: 1000/1000 random inputs satisfy the hypotheses

mutant                                                   T1  T2   verdict
step32 := fun _ => default                               ✗   -    killed
step32 := fun x => x                                     ✗   -    killed
step32: 4:26: swap the branches of if                    ✗   -    killed
step32: 4:8: = ↦ ≠                                       ✗   -    killed
step32: 4:10: 0xFFFFFFFF ↦ 4294967296                    ✗   -    killed
step32: 4:10: 0xFFFFFFFF ↦ 4294967294                    ✗   -    killed
step32: 4:26: 0 ↦ 1                                      ✗   -    killed
step32: 4:35: + ↦ -                                      ✗   -    killed
step32: 4:37: 1 ↦ 2                                      ✗   -    killed
step32: 4:37: 1 ↦ 0                                      ✗   -    killed
step64 := fun _ => default                               -   ✗    killed
step64 := fun x => x                                     -   ✗    killed
step64: 7:34: swap the branches of if                    -   ✗    killed
step64: 7:8: = ↦ ≠                                       -   ✗    killed
step64: 7:10: 0xFFFFFFFFFFFFFFFF ↦ 18446744073709551616  -   ✗    killed
step64: 7:10: 0xFFFFFFFFFFFFFFFF ↦ 18446744073709551614  -   ✗    killed
step64: 7:34: 0 ↦ 1                                      -   ✗    killed
step64: 7:43: + ↦ -                                      -   ✗    killed
step64: 7:45: 1 ↦ 2                                      -   ✗    killed
step64: 7:45: 1 ↦ 0                                      -   ✗    killed

20 mutants: 20 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
-/
#guard_msgs in
#assay Forms.Unsigned.step32 Forms.Unsigned.step64
