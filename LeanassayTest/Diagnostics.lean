import Leanassay
import Examples.Forms.Diagnostics

-- `#assay` audits theorem statements even while proofs are unfinished (`README.md`).
-- Kept in `LeanassayTest/` so `Examples/` remains `sorry`-free under `leankeel.toml`.
set_option warn.sorry false in
private theorem inc_wrong (n : Nat) : Forms.Diagnostics.inc n = n := sorry

-- Uncovered baseline warnings: `no inputs generated`, `may be vacuous`, and `FAILS on the original`.
set_option assay.samples 40 in
/--
info: theorems, run on the original functions:
  T1 inc_pos: 80/80 random inputs satisfy the hypotheses
  T2 inc_empty: no inputs generated; generation failed on 40 attempts
  T3 inc_vacuous: no input satisfies the hypotheses (3200 random inputs)
  T4 inc_wrong: FAILS on the original: n := 0

mutant                   T1  T2  T3  T4   verdict
inc := fun _ => default  ✗   ?   ?   ?    killed
inc := fun _ => zero     ✗   ?   ?   ?    killed
inc := fun x => x        ✗   ?   ?   ?    killed
inc: 18:30: + ↦ -        ✗   ?   ?   ?    killed
inc: 18:32: 1 ↦ 2        ·   ?   ?   ?    untested
inc: 18:32: 1 ↦ 0        ✗   ?   ?   ?    killed

6 mutants: 5 killed, 0 holes, 1 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
---
warning: inc_empty: the generators produced no inputs, so the theorem was not tested
---
warning: inc_vacuous: no input satisfies the hypotheses; the theorem may be vacuous
---
warning: inc_wrong fails on the original functions
-/
#guard_msgs in
#assay Forms.Diagnostics.inc using Forms.Diagnostics.inc_pos Forms.Diagnostics.inc_empty Forms.Diagnostics.inc_vacuous inc_wrong

-- Option boundaries: `assay.seed 1`, `assay.samples 0`, `assay.minSatisfied 0`, `assay.maxSize 0`,
-- and `assay.enumLimit 0` (also exercising colliding function labels `Left.step` vs `Right.step`).
set_option assay.samples 40 in
set_option assay.seed 1 in
/--
info: theorems, run on the original functions:
  T1 inc_pos: 80/80 random inputs satisfy the hypotheses

mutant                   T1   verdict
inc := fun _ => default  ✗    killed
inc := fun _ => zero     ✗    killed
inc := fun x => x        ✗    killed
inc: 18:30: + ↦ -        ✗    killed
inc: 18:32: 1 ↦ 2        ·    HOLE
inc: 18:32: 1 ↦ 0        ✗    killed

6 mutants: 5 killed, 1 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
---
warning: hole: `inc: 18:32: 1 ↦ 2` satisfies every theorem but changes the output on an input that satisfies the hypotheses of inc_pos: n := 0
-/
#guard_msgs in
#assay Forms.Diagnostics.inc using Forms.Diagnostics.inc_pos

set_option assay.samples 0 in
/--
info: theorems, run on the original functions:
  T1 inc_pos: no input satisfies the hypotheses (0 random inputs)

mutant                   T1   verdict
inc := fun _ => default  ?    untested
inc := fun _ => zero     ?    untested
inc := fun x => x        ?    untested
inc: 18:30: + ↦ -        ?    untested
inc: 18:32: 1 ↦ 2        ?    untested
inc: 18:32: 1 ↦ 0        ?    untested

6 mutants: 0 killed, 0 holes, 6 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
---
warning: inc_pos: no input satisfies the hypotheses; the theorem may be vacuous
---
warning: no broken version of `Forms.Diagnostics.inc` was killed; the theorems are not shown to constrain it
-/
#guard_msgs in
#assay Forms.Diagnostics.inc using Forms.Diagnostics.inc_pos

set_option assay.samples 5 in
set_option assay.minSatisfied 0 in
/--
info: theorems, run on the original functions:
  T1 inc_pos: 5/5 random inputs satisfy the hypotheses

mutant                   T1   verdict
inc := fun _ => default  ✗    killed
inc := fun _ => zero     ✗    killed
inc := fun x => x        ✗    killed
inc: 18:30: + ↦ -        ✗    killed
inc: 18:32: 1 ↦ 2        ·    HOLE
inc: 18:32: 1 ↦ 0        ✗    killed

6 mutants: 5 killed, 1 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
---
warning: hole: `inc: 18:32: 1 ↦ 2` satisfies every theorem but changes the output on an input that satisfies the hypotheses of inc_pos: n := 0
-/
#guard_msgs in
#assay Forms.Diagnostics.inc using Forms.Diagnostics.inc_pos

set_option assay.samples 20 in
set_option assay.maxSize 0 in
/--
info: theorems, run on the original functions:
  T1 inc_pos: 80/80 random inputs satisfy the hypotheses

mutant                   T1   verdict
inc := fun _ => default  ✗    killed
inc := fun _ => zero     ✗    killed
inc := fun x => x        ✗    killed
inc: 18:30: + ↦ -        ✗    killed
inc: 18:32: 1 ↦ 2        ·    HOLE
inc: 18:32: 1 ↦ 0        ✗    killed

6 mutants: 5 killed, 1 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
---
warning: hole: `inc: 18:32: 1 ↦ 2` satisfies every theorem but changes the output on an input that satisfies the hypotheses of inc_pos: n := 0
-/
#guard_msgs in
#assay Forms.Diagnostics.inc using Forms.Diagnostics.inc_pos

set_option assay.samples 20 in
set_option assay.enumLimit 0 in
/--
info: theorems, run on the original functions:
  T1 steps_spec.1: 80/80 random inputs satisfy the hypotheses
  T2 steps_spec.2: 80/80 random inputs satisfy the hypotheses

mutant                          T1  T2   verdict
Left.step := fun _ => default   ✗   -    killed
Left.step := fun _ => false     ✗   -    killed
Left.step := fun _ => true      ✗   -    killed
Left.step := fun x => x         ✗   -    killed
Right.step := fun _ => default  -   ✗    killed
Right.step := fun _ => false    -   ✗    killed
Right.step := fun _ => true     -   ✗    killed

8 mutants: 7 killed, 0 holes, 0 untested, 1 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
-/
#guard_msgs in
#assay Forms.Collide.Left.step Forms.Collide.Right.step using Forms.Collide.steps_spec

-- Root-namespace `open` isolation (`wrap` anonymous-namespace `section ... end` and `elabText`).
/--
info: theorems, run on the original functions:
  T1 topLevelBump_spec.1: 2/2 all inputs satisfy the hypotheses
  T2 topLevelBump_spec.2: 2/2 all inputs satisfy the hypotheses

mutant                                        T1  T2   verdict
topLevelBump := fun _ => default              ✗   -    killed
topLevelBump := fun _ => zero                 ✗   -    killed
topLevelBump: 10:13: swap the branches of if  ✗   -    killed
topLevelBump: 10:13: 1 ↦ 2                    ✗   -    killed
topLevelBump: 10:13: 1 ↦ 0                    ✗   -    killed
topLevelBump: 10:20: 2 ↦ 3                    ✗   -    killed
topLevelBump: 10:20: 2 ↦ 1                    ✗   -    killed

7 mutants: 7 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
-/
#guard_msgs in
#assay topLevelBump

/-- error: Unknown identifier `hiddenHelper` -/
#guard_msgs in
#check hiddenHelper

-- Renaming boundaries and closed-section scope tracking (`structInstField`, `namedArgument`,
-- closed `section` conflicting `open`/`variable`, and multi-part lowercase namespace).
set_option assay.samples 40 in
/--
info: theorems, run on the original functions:
  T1 adjust_eq: 80/80 random inputs satisfy the hypotheses

mutant                      T1   verdict
adjust := fun _ => default  ✗    killed
adjust := fun _ => zero     ✗    killed
adjust := fun x => x        ✗    killed
adjust: 57:14: + ↦ -        ✗    killed
adjust: 57:16: 1 ↦ 2        ✗    killed
adjust: 57:16: 1 ↦ 0        ✗    killed

6 mutants: 6 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
-/
#guard_msgs in
#assay proved.auditMod.adjust

-- Position-based caller deduplication across distinct namespaces with identical source text.
/--
info: theorems, run on the original functions:
  T1 relays_spec.1: 2/2 all inputs satisfy the hypotheses
  T2 relays_spec.2: 2/2 all inputs satisfy the hypotheses

mutant                      T1  T2   verdict
invert := fun _ => default  ✗   ✗    killed
invert := fun _ => false    ✗   ✗    killed
invert := fun _ => true     ✗   ✗    killed
invert := fun x => x        ✗   ✗    killed

4 mutants: 4 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
-/
#guard_msgs in
#assay Forms.DupCaller.invert

-- Unary minus suppression and type-ascribed wildcard pattern recognition.
/--
info: theorems, run on the original functions:
  T1 signedCode_spec.1: 1/1 all inputs satisfy the hypotheses
  T2 signedCode_spec.2: 1/1 all inputs satisfy the hypotheses
  T3 signedCode_spec.3: 1/1 all inputs satisfy the hypotheses

mutant                                                                     T1  T2  T3   verdict
signedCode := fun _ => default                                             ✗   ✗   ✗    killed
signedCode: 83:18: | some true => 1 ↦ -1                                   ✗   ·   ·    killed
signedCode: 84:19: | some false => -1 ↦ 1                                  ·   ✗   ·    killed
signedCode: 85:26: | (x : Option Bool) => if x.isSome then 0 else -2 ↦ 1   ·   ·   ✗    killed
signedCode: 85:26: | (x : Option Bool) => if x.isSome then 0 else -2 ↦ -1  ·   ·   ✗    killed
signedCode: 83:18: 1 ↦ 2                                                   ✗   ·   ·    killed
signedCode: 83:18: 1 ↦ 0                                                   ✗   ·   ·    killed
signedCode: 84:20: 1 ↦ 2                                                   ·   ✗   ·    killed
signedCode: 84:20: 1 ↦ 0                                                   ·   ✗   ·    killed
signedCode: 85:43: swap the branches of if                                 ·   ·   ✗    killed
signedCode: 85:51: 2 ↦ 3                                                   ·   ·   ✗    killed
signedCode: 85:51: 2 ↦ 1                                                   ·   ·   ✗    killed

15 mutants: 12 killed, 0 holes, 0 untested, 1 equivalent, 0 timed out, 2 stillborn, 0 unwired, 0 errors
-/
#guard_msgs in
#assay Forms.MutantSyntax.signedCode

-- `Leanassay.assumed` soundness boundary when a `Fin` quantifier exceeds `assay.enumLimit`
-- (`enumLimit 2` refuses to approximate the quantifier; `enumLimit 4` enumerates all 4 indices).
set_option assay.enumLimit 2 in
/--
info: theorems, run on the original functions:
  T1 edgeSum_eq: not executable: `∀ (i : Fin 4), Forms.AssumedBoundary.inBounds xs ↑i` is not decidable

mutant                         T1   verdict
edgeSum := fun _ _ => default  ?    untested
edgeSum := fun _ _ => zero     ?    untested
edgeSum: 101:28: + ↦ -         ?    untested

9 mutants: 0 killed, 0 holes, 3 untested, 0 equivalent, 0 timed out, 6 stillborn, 0 unwired, 0 errors
---
warning: edgeSum_eq is not executable, so no broken version is run against it: `∀ (i : Fin 4), Forms.AssumedBoundary.inBounds xs ↑i` is not decidable
---
warning: no broken version of `Forms.AssumedBoundary.edgeSum` was killed; the theorems are not shown to constrain it
-/
#guard_msgs in
#assay Forms.AssumedBoundary.edgeSum

set_option assay.enumLimit 4 in
/--
info: theorems, run on the original functions:
  T1 edgeSum_eq: 616/1000 random inputs satisfy the hypotheses

mutant                         T1   verdict
edgeSum := fun _ _ => default  ✗    killed
edgeSum := fun _ _ => zero     ✗    killed
edgeSum: 101:28: + ↦ -         ✗    killed

9 mutants: 3 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 6 stillborn, 0 unwired, 0 errors
-/
#guard_msgs in
#assay Forms.AssumedBoundary.edgeSum

-- Parameterized inductive with user-supplied instances, audited twice consecutively to verify
-- both `ensureInstances` instance detection and deterministic reproducibility.
instance [Plausible.Arbitrary α] : Plausible.Arbitrary (Forms.ParamInduct.Boxed α) where
  arbitrary := Forms.ParamInduct.Boxed.item <$> Plausible.Arbitrary.arbitrary

instance : Plausible.Shrinkable (Forms.ParamInduct.Boxed α) := {}

set_option assay.samples 40 in
/--
info: theorems, run on the original functions:
  T1 unboxBool_item: 2/2 all inputs satisfy the hypotheses

mutant                         T1   verdict
unboxBool := fun _ => default  ✗    killed
unboxBool := fun _ => false    ✗    killed
unboxBool := fun _ => true     ✗    killed

3 mutants: 3 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
-/
#guard_msgs in
#assay Forms.ParamInduct.unboxBool

set_option assay.samples 40 in
/--
info: theorems, run on the original functions:
  T1 unboxBool_item: 2/2 all inputs satisfy the hypotheses

mutant                         T1   verdict
unboxBool := fun _ => default  ✗    killed
unboxBool := fun _ => false    ✗    killed
unboxBool := fun _ => true     ✗    killed

3 mutants: 3 killed, 0 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
-/
#guard_msgs in
#assay Forms.ParamInduct.unboxBool

-- Unsynthesizable typeclass after specializing `Type` to `Int`, and `Nat.rec` recursive predicate.
/--
info: theorems, run on the original functions:
  T1 keepTagged_eq: not executable: cannot synthesize `Forms.CheckBounds.NonIntTag Int` after specializing type variables to `Int`

mutant                        T1   verdict
keepTagged := fun _ _ x => x  ?    untested

1 mutants: 0 killed, 0 holes, 1 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
---
warning: keepTagged_eq is not executable, so no broken version is run against it: cannot synthesize `Forms.CheckBounds.NonIntTag Int` after specializing type variables to `Int`
---
warning: no broken version of `Forms.CheckBounds.keepTagged` was killed; the theorems are not shown to constrain it
-/
#guard_msgs in
#assay Forms.CheckBounds.keepTagged

/--
info: theorems, run on the original functions:
  T1 alwaysTwo_even.1: 2/2 all inputs satisfy the hypotheses
  T2 alwaysTwo_even.2: not executable: `Forms.CheckBounds.evenByRec (Forms.CheckBounds.alwaysTwo b)` is not decidable

mutant                         T1  T2   verdict
alwaysTwo := fun _ => default  ✗   ?    killed
alwaysTwo := fun _ => zero     ✗   ?    killed
alwaysTwo: 135:13: 2 ↦ 3       ✗   ?    killed
alwaysTwo: 135:13: 2 ↦ 1       ✗   ?    killed
alwaysTwo: 135:20: 2 ↦ 3       ✗   ?    killed
alwaysTwo: 135:20: 2 ↦ 1       ✗   ?    killed

7 mutants: 6 killed, 0 holes, 0 untested, 1 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors
---
warning: alwaysTwo_even.2 is not executable, so no broken version is run against it: `Forms.CheckBounds.evenByRec (Forms.CheckBounds.alwaysTwo b)` is not decidable
-/
#guard_msgs in
#assay Forms.CheckBounds.alwaysTwo
