import Leanassay
import Examples.Forms.Diagnostics
import Examples.Forms.Uncompared

-- `assay.verbose` shows the equivalent and stillborn mutants, with the error of each stillborn one.
set_option assay.verbose true in
/--
info: theorems, run on the original functions:
  T1 edgeSum_eq: 616/1000 random inputs satisfy the hypotheses

mutant                         T1   verdict
edgeSum := fun _ _ => default  ✗    killed
edgeSum := fun _ _ => zero     ✗    killed
edgeSum: 101:6: 0 ↦ 1               stillborn: Application type mismatch: The argument h ⟨0, of_decide_eq_true (id (Eq.refl true))⟩ has type inBounds xs ↑⟨0, ⋯⟩ but is expected to have type 1 < xs.size in the application xs[1]
edgeSum: 101:13: 0 ↦ 1              stillborn: Application type mismatch: The argument h ⟨1, of_decide_eq_true (id (Eq.refl true))⟩ has type inBounds xs ↑⟨1, ⋯⟩ but is expected to have type 0 < xs.size in the application xs[0]
edgeSum: 101:28: + ↦ -         ✗    killed
edgeSum: 101:33: 3 ↦ 4              stillborn: Application type mismatch: The argument h ⟨3, of_decide_eq_true (id (Eq.refl true))⟩ has type inBounds xs ↑⟨3, ⋯⟩ but is expected to have type 4 < xs.size in the application xs[4]
edgeSum: 101:33: 3 ↦ 2              stillborn: Application type mismatch: The argument h ⟨3, of_decide_eq_true (id (Eq.refl true))⟩ has type inBounds xs ↑⟨3, ⋯⟩ but is expected to have type 2 < xs.size in the application xs[2]
edgeSum: 101:40: 3 ↦ 4              stillborn: Tactic `decide` proved that the proposition 4 < 4 is false
edgeSum: 101:40: 3 ↦ 2              stillborn: Application type mismatch: The argument h ⟨2, of_decide_eq_true (id (Eq.refl true))⟩ has type inBounds xs ↑⟨2, ⋯⟩ but is expected to have type 3 < xs.size in the application xs[3]

9 mutants: 3 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 6 stillborn, 0 unwired, 0 errors
-/
#guard_msgs in
#assay Forms.AssumedBoundary.edgeSum

set_option assay.verbose true in
/--
info: theorems, run on the original functions:
  T1 alwaysTwo_even.1: 2/2 all inputs satisfy the hypotheses
  T2 alwaysTwo_even.2: not executable: `Forms.CheckBounds.evenByRec (Forms.CheckBounds.alwaysTwo b)` is not decidable

mutant                                      T1  T2   verdict
alwaysTwo := fun _ => default               ✗   ?    killed
alwaysTwo := fun _ => zero                  ✗   ?    killed
alwaysTwo: 135:13: swap the branches of if           equivalent
alwaysTwo: 135:13: 2 ↦ 3                    ✗   ?    killed
alwaysTwo: 135:13: 2 ↦ 1                    ✗   ?    killed
alwaysTwo: 135:20: 2 ↦ 3                    ✗   ?    killed
alwaysTwo: 135:20: 2 ↦ 1                    ✗   ?    killed

7 mutants: 6 killed, 0 holes, 0 untested, 1 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
---
warning: alwaysTwo_even.2 is not executable, so no broken version is run against it: `Forms.CheckBounds.evenByRec (Forms.CheckBounds.alwaysTwo b)` is not decidable
-/
#guard_msgs in
#assay Forms.CheckBounds.alwaysTwo

set_option assay.warnOnUntested true in
/--
info: theorems, run on the original functions:
  T1 shift_zero: 1000/1000 random inputs satisfy the hypotheses

mutant              T1   verdict
shift: 6:44: * ↦ +  ✗    killed
shift: 6:46: 2 ↦ 3  ·    untested
shift: 6:46: 2 ↦ 1  ·    untested
shift: 6:48: + ↦ -  ✗    killed

4 mutants: 2 killed, 0 holes, 2 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
---
warning: 2 broken versions of `Forms.Uncompared.shift` are untested; the theorems are not shown to rule them out
-/
#guard_msgs in
#assay Forms.Uncompared.shift
