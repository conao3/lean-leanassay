import Leanassay
import Examples.Forms.Quantifiers

/--
info: theorems, run on the original functions:
  T1 hasLane: 1000/1000 random inputs satisfy the hypotheses
  T2 combined.1: 1000/1000 random inputs satisfy the hypotheses
  T3 combined.2: 1000/1000 random inputs satisfy the hypotheses

mutant                                 T1  T2  T3   verdict
select := fun _ => first               ✗   ·   ✗    killed
select := fun _ => second              ✗   ·   ✗    killed
select: 9:17: swap the branches of if  ✗   ·   ✗    killed
select: 9:8: = ↦ ≠                     ✗   ·   ✗    killed
select: 9:10: 0 ↦ 1                    ✗   ·   ✗    killed

5 mutants: 5 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
---
warning: combined.1 killed no broken version, while the other theorems killed some it held on; it is not shown to constrain the functions
-/
#guard_msgs in
#assay Forms.Quantifiers.select
