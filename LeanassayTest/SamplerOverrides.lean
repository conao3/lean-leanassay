import Leanassay
import Examples.Forms.SamplerOverrides

/--
info: theorems, run on the original functions:
  T1 startsSelected_list: 1000/1000 random inputs satisfy the hypotheses
  T2 startsSelected_nested: 503/1000 random inputs satisfy the hypotheses
  T3 startsSelected_pair: 1000/1000 random inputs satisfy the hypotheses
  T4 startsSelected_sigma: 1000/1000 random inputs satisfy the hypotheses
  T5 startsSelected_sigma_fn: 1000/1000 random inputs satisfy the hypotheses
  T6 startsSelected_ulift: 1000/1000 random inputs satisfy the hypotheses
  T7 startsSelected_noshrink: 1000/1000 random inputs satisfy the hypotheses
  T8 callbackCount_eq: 1000/1000 random inputs satisfy the hypotheses
  T9 firstSelected_eq: 1000/1000 random inputs satisfy the hypotheses

mutant                              T1  T2  T3  T4  T5  T6  T7  T8  T9   verdict
startsSelected := fun _ => default  ✗   ✗   ✗   ✗   ✗   ✗   ✗   -   -    killed
startsSelected := fun _ => false    ✗   ✗   ✗   ✗   ✗   ✗   ✗   -   -    killed
startsSelected: 28:12: == ↦ !=      ✗   ✗   ✗   ✗   ✗   ✗   ✗   -   -    killed
callbackCount := fun _ => default   -   -   -   -   -   -   -   ✗   -    killed
callbackCount := fun _ => zero      -   -   -   -   -   -   -   ✗   -    killed
firstSelected := fun _ => default   -   -   -   -   -   -   -   -   ✗    killed
firstSelected := fun _ => false     -   -   -   -   -   -   -   -   ✗    killed
firstSelected: 79:6: 0 ↦ 1          -   -   -   -   -   -   -   -   ✗    killed
firstSelected: 79:10: == ↦ !=       -   -   -   -   -   -   -   -   ✗    killed

11 mutants: 9 killed, 0 holes, 0 untested, 2 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
-/
#guard_msgs in
#assay Forms.SamplerOverrides.startsSelected Forms.SamplerOverrides.callbackCount Forms.SamplerOverrides.firstSelected

/--
info: theorems, run on the original functions:
  T1 depIndex_lt: not executable: no `Arbitrary` or `SampleableExt` sampler for `(n : Nat) × Fin n`

mutant                        T1   verdict
depIndex := fun _ => default  ?    untested
depIndex := fun _ => zero     ?    untested

2 mutants: 0 killed, 0 holes, 2 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
---
warning: depIndex_lt is not executable, so no broken version is run against it: no `Arbitrary` or `SampleableExt` sampler for `(n : Nat) × Fin n`
---
warning: no broken version of `Forms.SamplerOverrides.depIndex` was killed; the theorems are not shown to constrain it
-/
#guard_msgs in
#assay Forms.SamplerOverrides.depIndex
