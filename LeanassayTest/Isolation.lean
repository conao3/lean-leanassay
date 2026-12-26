import Leanassay

/-!
Broken versions that don't terminate on one input: `assay.timeout` abandons them, the rest of the
run goes on, and the process still exits. The audited function is in this file, so the holes are
reported where the source is changed. The audited functions come before the first `#guard_msgs`, whose
expected output would otherwise move the lines in the labels.
-/

partial def spin (n : Nat) : Nat := spin n

def settle (b : Bool) : Nat :=
  if b == b then 1 else spin 0

theorem settle_pos (b : Bool) : 0 < settle b := by
  simp [settle]

def scale (n : Nat) : Nat :=
  n * 2

theorem scale_zero : scale 0 = 0 := rfl

theorem scale_le (n : Nat) : n ≤ scale n := by
  unfold scale
  omega

set_option assay.timeout 5000 in
/--
info: theorems, run on the original functions:
  T1 settle_pos: 2/2 all inputs satisfy the hypotheses

mutant                                  T1   verdict
settle := fun _ => default              ✗    killed
settle := fun _ => zero                 ✗    killed
settle: 13:18: swap the branches of if  ?    timeout
settle: 13:8: == ↦ !=                   ?    timeout
settle: 13:18: 1 ↦ 2                    ·    HOLE
settle: 13:18: 1 ↦ 0                    ✗    killed

7 mutants: 3 killed, 1 holes, 0 untested, 1 equivalent, 2 timed out, 0 stillborn, 0 unwired, 0 errors
---
warning: 2 broken versions of `settle` timed out; the theorems are not shown to rule them out
---
warning: hole: `settle: 13:18: 1 ↦ 2` satisfies every theorem but changes the output on an input that satisfies the hypotheses of settle_pos: b := false
-/
#guard_msgs in
#assay settle

-- A line before `#assay` is reported as `+0`; the columns are those of the changed source.
/--
@ +1:0...12
info: theorems, run on the original functions:
  T1 scale_zero: 1/1 all inputs satisfy the hypotheses
  T2 scale_le: 1000/1000 random inputs satisfy the hypotheses

mutant                     T1  T2   verdict
scale := fun _ => default  ·   ✗    killed
scale := fun _ => zero     ·   ✗    killed
scale := fun x => x        ·   ·    HOLE
scale: 19:5: * ↦ +         ✗   ·    killed
scale: 19:7: 2 ↦ 3         ·   ·    HOLE
scale: 19:7: 2 ↦ 1         ·   ·    HOLE

6 mutants: 3 killed, 3 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
---
@ +0:4...9
warning: hole: `scale := fun x => x` satisfies every theorem but changes the output on an input that satisfies the hypotheses of scale_le: n := 1
---
@ +0:6...7
warning: hole: `scale: 19:7: 2 ↦ 3` satisfies every theorem but changes the output on an input that satisfies the hypotheses of scale_le: n := 1
---
@ +0:6...7
warning: hole: `scale: 19:7: 2 ↦ 1` satisfies every theorem but changes the output on an input that satisfies the hypotheses of scale_le: n := 1
-/
#guard_msgs (positions := true) in
#assay scale

-- `isolated` returns the result of a run that ends, passes on its error, and gives up at the
-- deadline without waiting for the input.
#eval (do
  let start ← IO.monoMsNow
  let done ← Leanassay.isolated (start + 30000) fun _ => return { held := 3 }
  unless done == { held := 3 } do throw (IO.userError s!"unexpected summary {repr done}")
  let failed ← (Leanassay.isolated (start + 30000) fun _ => throw (IO.userError "boom")).toBaseIO
  unless failed matches .error _ do throw (IO.userError "expected the error of the run")
  -- A finite result at the deadline must not slip through between polls.
  let deadline := (← IO.monoMsNow) + 17
  let late ← Leanassay.isolated deadline fun _ => do
    while (← IO.monoMsNow) < deadline do IO.sleep 1
    return { held := 1, exhaustive := true }
  unless late == .stopped do throw (IO.userError s!"unexpected late summary {repr late}")
  let begun ← IO.monoMsNow
  let stopped ← Leanassay.isolated (begun + 100) fun _ => return { held := spin 1 }
  unless stopped == .stopped do throw (IO.userError s!"unexpected summary {repr stopped}")
  unless (← IO.monoMsNow) < begun + 20000 do throw (IO.userError "the deadline was not kept") : IO Unit)
