import Leanassay
import Examples.Forms.PropStruct

/--
info: theorems, run on the original functions:
  T1 adjust_safe.1: 2/2 all inputs satisfy the hypotheses
  T2 adjust_safe.2: 2/2 all inputs satisfy the hypotheses
  T3 adjust_safe.3: 2/2 all inputs satisfy the hypotheses
  T4 adjust_past_end: 2/2 all inputs satisfy the hypotheses
  T5 adjust_with_slot: 2/2 all inputs satisfy the hypotheses

mutant                                 T1  T2  T3  T4  T5   verdict
adjust := fun _ => default             ·   ·   ✗   ✗   ?    killed
adjust := fun _ => zero                ·   ·   ✗   ✗   ?    killed
adjust: 4:16: swap the branches of if  ·   ·   ·   ·   ·    HOLE
adjust: 4:16: 1 ↦ 2                    ·   ·   ·   ·   ·    HOLE
adjust: 4:16: 1 ↦ 0                    ·   ·   ✗   ✗   ·    killed
adjust: 4:23: 2 ↦ 3                    ✗   ✗   ·   ·   ·    killed
adjust: 4:23: 2 ↦ 1                    ·   ·   ·   ·   ·    HOLE

7 mutants: 4 killed, 3 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
---
warning: adjust_with_slot killed no broken version, while the other theorems killed some it held on; it is not shown to constrain the functions
---
warning: hole: `adjust: 4:16: swap the branches of if` satisfies every theorem but changes the output on an input that satisfies the hypotheses of adjust_safe.1: flag := false
---
warning: hole: `adjust: 4:16: 1 ↦ 2` satisfies every theorem but changes the output on an input that satisfies the hypotheses of adjust_safe.1: flag := true
---
warning: hole: `adjust: 4:23: 2 ↦ 1` satisfies every theorem but changes the output on an input that satisfies the hypotheses of adjust_safe.1: flag := false
-/
#guard_msgs in
#assay Forms.PropStruct.adjust
