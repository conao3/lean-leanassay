import Leanassay
import Examples.Forms.FiniteGuards

set_option assay.enumLimit 3
/--
info: theorems, run on the original functions:
  T1 lastHasValue: 1000/1000 random inputs satisfy the hypotheses
  T2 someHasValue: 1000/1000 random inputs satisfy the hypotheses
  T3 onlyExpectedValue: 1000/1000 random inputs satisfy the hypotheses
  T4 isLast_iff: 877/877 random inputs satisfy the hypotheses; generation failed on 123 attempts

mutant                                 T1  T2  T3  T4   verdict
select := fun _ _ => default           ✗   ✗   ·   -    killed
select := fun _ _ => none              ✗   ✗   ·   -    killed
select: 4:21: swap the branches of if  ✗   ·   ·   -    killed
select: 4:12: = ↦ ≠                    ✗   ·   ·   -    killed
select: 4:14: 2 ↦ 3                    ✗   ✗   ·   -    killed
select: 4:14: 2 ↦ 1                    ✗   ·   ·   -    killed
isLast := fun _ _ => default           -   -   -   ✗    killed
isLast := fun _ _ => false             -   -   -   ✗    killed
isLast := fun _ _ => true              -   -   -   ✗    killed
isLast: 24:9: + ↦ -                    -   -   -   ✗    killed
isLast: 24:11: 1 ↦ 2                   -   -   -   ✗    killed
isLast: 24:11: 1 ↦ 0                   -   -   -   ✗    killed
isLast: 24:13: == ↦ !=                 -   -   -   ✗    killed

13 mutants: 13 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
---
warning: onlyExpectedValue killed no broken version, while the other theorems killed some it held on; it is not shown to constrain the functions
-/
#guard_msgs in
#assay Forms.FiniteGuards.select Forms.FiniteGuards.isLast
