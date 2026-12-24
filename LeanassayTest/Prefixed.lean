import Leanassay
import Examples.Forms.Prefixed

/--
info: theorems, run on the original functions:
  T1 spec: 1000/1000 random inputs satisfy the hypotheses

mutant                      T1   verdict
double := fun _ => default  ✗    killed
double := fun _ => zero     ✗    killed
double := fun x => x        ✗    killed
double: 3:33: + ↦ -         ✗    killed

4 mutants: 4 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
-/
#guard_msgs in
#assay Forms.Prefixed.double
