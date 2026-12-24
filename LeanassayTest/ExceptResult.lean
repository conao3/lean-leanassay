import Leanassay
import Examples.Forms.ExceptResult

/--
info: theorems, run on the original functions:
  T1 ticket_one: 1/1 all inputs satisfy the hypotheses
  T2 ticket_zero: 1/1 all inputs satisfy the hypotheses
  T3 ticket_ne_error_false: 1000/1000 random inputs satisfy the hypotheses

mutant                                 T1  T2  T3   verdict
ticket := fun _ => default             ✗   ✗   ✗    killed
ticket := fun _ => error false         ✗   ✗   ✗    killed
ticket := fun _ => error true          ✗   ·   ·    killed
ticket: 4:18: swap the branches of if  ✗   ✗   ·    killed
ticket: 4:8: == ↦ !=                   ✗   ✗   ·    killed
ticket: 4:11: 0 ↦ 1                    ✗   ✗   ·    killed
ticket: 4:50: swap the branches of if  ✗   ·   ·    killed
ticket: 4:40: == ↦ !=                  ✗   ·   ·    killed
ticket: 4:43: 1 ↦ 2                    ✗   ·   ·    killed
ticket: 4:43: 1 ↦ 0                    ✗   ·   ·    killed
ticket: 4:54: 2 ↦ 3                    ✗   ·   ·    killed
ticket: 4:54: 2 ↦ 1                    ✗   ·   ·    killed
ticket: 4:65: 3 ↦ 4                    ·   ·   ·    HOLE
ticket: 4:65: 3 ↦ 2                    ·   ·   ·    HOLE

14 mutants: 12 killed, 2 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
---
warning: hole: `ticket: 4:65: 3 ↦ 4` satisfies every theorem but changes the output on an input that satisfies the hypotheses of ticket_ne_error_false: n := 2
---
warning: hole: `ticket: 4:65: 3 ↦ 2` satisfies every theorem but changes the output on an input that satisfies the hypotheses of ticket_ne_error_false: n := 2
-/
#guard_msgs in
#assay Forms.ticket
