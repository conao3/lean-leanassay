import Leanassay

open Lean Leanassay

/-!
Unit tests for pure helpers in `Leanassay.Source`, `Leanassay.Mutant`, and `Leanassay.Command`.
-/

-- `applyEdits`: empty, adjacent, unsorted, insertion, and deletion edits on a subspan.
#guard applyEdits "abcdef" ⟨1⟩ ⟨5⟩ #[] == "bcde"
#guard applyEdits "abcdef" ⟨0⟩ ⟨6⟩ #[
    { start := ⟨3⟩, stop := ⟨4⟩, replacement := "D" },
    { start := ⟨1⟩, stop := ⟨3⟩, replacement := "BC" }
  ] == "aBCDef"
#guard applyEdits "x + y" ⟨0⟩ ⟨5⟩ #[
    { start := ⟨2⟩, stop := ⟨2⟩, replacement := "(" },
    { start := ⟨5⟩, stop := ⟨5⟩, replacement := ")" }
  ] == "x (+ y)"
#guard applyEdits "abcdef" ⟨0⟩ ⟨6⟩ #[
    { start := ⟨1⟩, stop := ⟨4⟩, replacement := "" }
  ] == "aef"

-- `isSuffixOf`: component-wise suffix checks.
#guard Leanassay.isSuffixOf `step `A.B.step
#guard Leanassay.isSuffixOf `B.step `A.B.step
#guard Leanassay.isSuffixOf `A.B.step `A.B.step
#guard !Leanassay.isSuffixOf `C.step `A.B.step
#guard !Leanassay.isSuffixOf `X.A.B.step `A.B.step

-- `mayRefer`: unqualified, suffix-qualified, variable dot-notation, lowercase namespace collision,
-- and private declaration names.
#guard mayRefer #[`proved.step] `step
#guard mayRefer #[`A.P.step] `P.step
#guard !mayRefer #[`A.P.step] `Q.step
#guard mayRefer #[`proved.step] `st.step
#guard mayRefer #[`proved.step] `st.inner.step (fun _ => false)
#guard !mayRefer #[`proved.step] `proved.otherMod.step (fun c => c == `proved.otherMod.step)
#guard mayRefer #[mkPrivateNameCore `MyMod `A.step] `step
#guard mayRefer #[mkPrivateNameCore `MyMod `A.step] `A.step

-- `resolveSourceFromOLean`: `.lake` root boundary guard and fallback layout.
#guard resolveSourceFromOLean
    (System.FilePath.mk "/work/pkg/.lake/build/lib/lean/Foo/Bar.olean") `Foo.Bar ==
  some (System.FilePath.mk "/work/pkg/Foo/Bar.lean")
#guard resolveSourceFromOLean
    (System.FilePath.mk "/work/pkg/.lake/packages/dep/.lake/build/lib/lean/Dep/Sub.olean") `Dep.Sub ==
  some (System.FilePath.mk "/work/pkg/.lake/packages/dep/Dep/Sub.lean")
#guard resolveSourceFromOLean
    (System.FilePath.mk "/store/pkg/build/lib/lean/Foo.olean") `Foo ==
  some (System.FilePath.mk "/store/pkg/Foo.lean")
#guard resolveSourceFromOLean
    (System.FilePath.mk "/Foo/Bar.olean") `Foo.Bar == none
#guard resolveSourceFromOLean
    (System.FilePath.mk "/build/lib/lean/Foo.olean") `Foo == none
#guard resolveSourceFromOLean
    (System.FilePath.mk "/work/pkg/.lake/build/lib/lean/Foo/Bar.olean") `Foo.Baz == none

-- `posOf`: 1-based line and character column with multibyte UTF-8 characters.
private def multibyteSrc : SourceFile :=
  { text := "def f := \"漢😀\"\ndef g := 1 + 2\n", commands := #[] }

#guard posOf multibyteSrc ⟨0⟩ == "1:1"
#guard posOf multibyteSrc ("def f := \"漢😀\"\n".rawEndPos) == "2:1"

-- `declNamespace`: root, nested namespace, and private declarations via parsed commands.
#eval (do
  let checkNs (code : String) (full : Name) (expected : Name) : Elab.Command.CommandElabM Unit := do
    let src ← parseSource "<unit>" code
    let some cmd := src.commands[0]? | throwError "missing parsed command"
    let actual := declNamespace cmd full
    unless actual == expected do
      throwError "expected namespace `{expected}`, got `{actual}`"
  checkNs "def top (n : Nat) : Nat := n" `top .anonymous
  checkNs "def Sub.fn (n : Nat) : Nat := n" `Root.Sub.fn `Root
  checkNs "def Sub.fn (n : Nat) : Nat := n" (mkPrivateNameCore `Mod `Root.Sub.fn) `Root :
  Elab.Command.CommandElabM Unit)

-- `enoughTested` and `countFor`.
#guard !enoughTested { held := 0, exhaustive := true } 0
#guard enoughTested { held := 1, exhaustive := true } 20
#guard !enoughTested { held := 19, discarded := 100 } 20
#guard enoughTested { held := 20, discarded := 100 } 20

#guard countFor 1000 30000 20 { held := 5, exhaustive := true } == 1000
#guard countFor 1000 30000 20 { held := 0, discarded := 0, generationFailures := 1000 } == 1000
#guard countFor 1000 30000 20 { held := 2, discarded := 998, counterexample := some ["x := 0"] } == 1000
#guard countFor 1000 30000 20 { held := 80, discarded := 920 } == 1000
#guard countFor 1000 30000 20 { held := 1, discarded := 999 } == 30000
#guard countFor 1000 500 20 { held := 10, discarded := 90 } == 1000

-- `ownerOf`: strips compiler-generated suffixes while preserving private prefixes.
#guard ownerOf `Pkg.step == `Pkg.step
#guard ownerOf `Pkg.step.match_1 == `Pkg.step
#guard ownerOf `Pkg.step._unary == `Pkg.step
#guard ownerOf (mkPrivateNameCore `Mod `Pkg.step.match_1) == mkPrivateNameCore `Mod `Pkg.step

-- `formatNames`, `fnLabel`, and `reachableDependents`.
#guard formatNames #[`A.f] == "`A.f`"
#guard formatNames #[`A.f, `B.g] == "`A.f`, `B.g`"

#guard fnLabel #[`Forms.A.step, `Forms.B.other] `Forms.A.step == "step"
#guard fnLabel #[`Forms.A.step, `Forms.B.step] `Forms.A.step == "A.step"
#guard fnLabel #[`Forms.A.step, `Forms.B.step] `Forms.B.step == "B.step"
#guard fnLabel #[`Left.Sub.step, `Right.Sub.step] `Left.Sub.step == "Left.Sub.step"
#guard fnLabel #[`step, `A.step] `step == "step"
#guard fnLabel #[`step, `A.step] `A.step == "A.step"

#guard reachableDependents #[
    (`f.match_1, #[`f]),
    (`caller, #[`f.match_1]),
    (`transitive, #[`caller]),
    (`unrelated, #[`other])
  ] #[`f] == #[`f, `caller, `transitive]

-- `cellOfOutcome`, `verdictFromCells`, and `verdictAfterCompare`.
private def okBase : Outcome := .ran { held := 50, discarded := 10 }

#guard cellOfOutcome okBase (.ran { counterexample := some ["n := 0"] }) 20 ==
  (.killed ["n := 0"], false)
#guard cellOfOutcome okBase (.ran { held := 20 }) 20 == (.held, false)
#guard cellOfOutcome okBase (.ran { held := 19 }) 20 == (.untested, false)
#guard cellOfOutcome okBase (.ran { held := 25, timedOut := true }) 20 == (.untested, true)
#guard cellOfOutcome (.ran { held := 0, discarded := 0, generationFailures := 10 })
  (.ran { held := 25 }) 20 == (.untested, false)
#guard cellOfOutcome (.untestable "no sampler") (.ran { held := 25 }) 20 == (.untested, false)

#guard verdictFromCells #[.held, .killed ["x := 1"]] true == some .killed
#guard verdictFromCells #[.held, .untested] true == some .timeout
#guard verdictFromCells #[.held, .untested] false == some .inconclusive
#guard verdictFromCells #[.skipped, .skipped] false == some .inconclusive
#guard verdictFromCells #[.held, .skipped] false == none

#guard verdictAfterCompare (some ("thm", ["x := 2"])) true false == .hole "thm" ["x := 2"]
#guard verdictAfterCompare none true true == .timeout
#guard verdictAfterCompare none false true == .equivalent
#guard verdictAfterCompare none false false == .inconclusive

-- `formatBaselineNote`, `baselineWarning?`, `formatReport`, `collectWarnings`, `holeMessages`.
#guard formatBaselineNote (.untestable "missing Decidable") == "not executable: missing Decidable"
#guard formatBaselineNote (.ran { counterexample := some ["n := 0"] }) ==
  "FAILS on the original: n := 0"
#guard formatBaselineNote (.ran { held := 0, discarded := 0, generationFailures := 5 }) ==
  "no inputs generated; generation failed on 5 attempts"
#guard formatBaselineNote (.ran { held := 0, discarded := 10 }) ==
  "no input satisfies the hypotheses (10 random inputs)"
#guard formatBaselineNote (.ran { held := 3, discarded := 1, timedOut := true }) ==
  "timed out"
#guard formatBaselineNote (.ran { held := 4, discarded := 0, exhaustive := true }) ==
  "4/4 all inputs satisfy the hypotheses"

#guard baselineWarning? "t1" (.ran { counterexample := some ["n := 0"] }) ==
  some "t1 fails on the original functions"
#guard baselineWarning? "t2" (.ran { held := 1, timedOut := true }) ==
  some "t2 timed out on the original functions"
#guard baselineWarning? "t3" (.ran { held := 0, discarded := 0, generationFailures := 4 }) ==
  some "t3: the generators produced no inputs, so the theorem was not tested"
#guard baselineWarning? "t4" (.ran { held := 0, discarded := 8 }) ==
  some "t4: no input satisfies the hypotheses; the theorem may be vacuous"
#guard baselineWarning? "t5" (.untestable "not decidable") ==
  some "t5 is not executable, so no broken version is run against it: not decidable"
#guard baselineWarning? "t6" okBase == none

private def sampleResults : Array MutantResult := #[
  { mutant := { fn := `Pkg.f, label := "f := fun _ => 0", change := .edits #[] },
    verdict := .killed,
    cells := #[.killed ["n := 1"], .held] },
  { mutant := { fn := `Pkg.f, label := "f: 1:1: + -> -", change := .edits #[] },
    verdict := .hole "t_main" ["n := 2"],
    cells := #[.held, .held] }
]

#guard collectWarnings #[`Pkg.f, `Pkg.g] #["t_main", "t_weak"] #[okBase, okBase] sampleResults == #[
  "no broken version of `Pkg.g` was killed; the theorems are not shown to constrain it",
  "t_weak killed no broken version, while the other theorems killed some it held on; it is not shown to constrain the functions"
]

#guard holeMessages sampleResults == #[
  "hole: `f: 1:1: + -> -` satisfies every theorem but changes the output on an input that satisfies the hypotheses of t_main: n := 2"
]

#guard (formatReport #["t_main", "t_weak"] #[okBase, okBase] sampleResults).endsWith
  "2 mutants: 1 killed, 1 holes, 0 untested, 0 equivalent, 0 timed out, 0 stillborn, 0 unwired, 0 errors"

-- `collectWarnings` on versions without a verdict from the theorems, and the rows of `formatReport`
-- that only `verbose` shows.
private def undecidedResults : Array MutantResult := #[
  { mutant := { fn := `Pkg.f, label := "a", change := .edits #[] }, verdict := .killed,
    cells := #[.killed []] },
  { mutant := { fn := `Pkg.f, label := "b", change := .edits #[] }, verdict := .timeout,
    cells := #[.untested] },
  { mutant := { fn := `Pkg.f, label := "c", change := .edits #[] }, verdict := .inconclusive,
    cells := #[.untested] },
  { mutant := { fn := `Pkg.f, label := "d", change := .edits #[] }, verdict := .inconclusive,
    cells := #[.untested] },
  { mutant := { fn := `Pkg.f, label := "e", change := .edits #[] }, verdict := .unwired,
    cells := #[], reason := "the copy of `g` uses `f`" },
  { mutant := { fn := `Pkg.f, label := "f", change := .edits #[] }, verdict := .error,
    cells := #[], reason := "first\n  second" },
  { mutant := { fn := `Pkg.f, label := "g", change := .edits #[] }, verdict := .stillborn,
    cells := #[], reason := "type\n  mismatch" }
]

#guard collectWarnings #[`Pkg.f] #["t"] #[okBase] undecidedResults == #[
  "1 broken version of `Pkg.f` was not run, because the copies still use original definitions: the copy of `g` uses `f`",
  "1 broken version of `Pkg.f` was not run to the end, because of an error: `f`: first second",
  "1 broken version of `Pkg.f` timed out; the theorems are not shown to rule them out"
]

#guard (collectWarnings #[`Pkg.f] #["t"] #[okBase] undecidedResults (warnOnUntested := true)).back? ==
  some "2 broken versions of `Pkg.f` are untested; the theorems are not shown to rule them out"

#guard (collectWarnings #[`Pkg.f] #["t"] #[okBase] undecidedResults
    (copyErrors := #[(`Pkg.f, "no\n  notation")]))[0]? ==
  some "the unmodified copy of `Pkg.f` does not elaborate, so the broken versions that edit its body are stillborn: no notation"

private def rowOf (report label : String) : Option String :=
  report.splitOn "\n" |>.find? (·.startsWith (label ++ " "))

#guard rowOf (formatReport #["t"] #[okBase] undecidedResults) "g" == none
#guard rowOf (formatReport #["t"] #[okBase] undecidedResults (verbose := true)) "g" ==
  some "g            stillborn: type mismatch"
#guard rowOf (formatReport #["t"] #[okBase] undecidedResults) "e" == some "e            unwired"

-- The names of `MutantVerdict` under `Verdict'`.
#guard (Verdict'.killed : Verdict') == MutantVerdict.killed
