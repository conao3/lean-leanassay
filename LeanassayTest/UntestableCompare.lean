import Leanassay
import Examples.Forms.UntestableCompare

/--
info: theorems, run on the original functions:
  T1 mkBox_nonneg: 1000/1000 random inputs satisfy the hypotheses

mutant              T1   verdict
mkBox: 8:33: + ↦ -  ·    untested
mkBox: 8:35: 1 ↦ 2  ·    untested
mkBox: 8:35: 1 ↦ 0  ·    untested

3 mutants: 0 killed, 0 holes, 3 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
---
warning: no broken version of `Forms.UntestableCompare.mkBox` was killed; the theorems are not shown to constrain it
-/
#guard_msgs in
#assay Forms.UntestableCompare.mkBox
