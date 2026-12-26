import Plausible

/-!
The run-time half of `#assay`: the values a generated check returns, and the loops that run a
check over random samples or over every value of a small type.
-/

open Plausible

namespace Leanassay

/-- The result of one input: the hypotheses did not hold, the conclusion held, or it did not. -/
inductive Verdict where
  | discarded
  | held
  | broke
  deriving Repr, BEq, Inhabited

/-- `verdict hyps concl` is `discarded` unless `hyps`, and then `held` or `broke` by `concl ()`. The
conclusion is computed only when the hypotheses hold. -/
def verdict (hyps : Bool) (concl : Unit → Bool) : Verdict :=
  if !hyps then .discarded else if concl () then .held else .broke

/-- Stands for the proof of a hypothesis in a generated check (`Leanassay/leankeel.toml` restricts
this axiom to `Leanassay/Runtime.lean`, `Leanassay/Check.lean`, and non-`#assay` runtime tests, and
only `eraseProofs` and `expandPropStructs` synthesize references to it).
Soundness invariant: every check built by `boolOf` evaluates to `true` only when the proposition
actually holds (never approximating truncated quantifier domains when `assay.enumLimit` is
exceeded), and `verdict` evaluates the conclusion thunk only after every hypothesis evaluates to
`true`. Because the compiler erases proof arguments, code under test that takes a precondition proof
runs only on inputs for which a valid proof exists. -/
axiom assumed (p : Prop) : p

/-- What running a clause over many inputs found. -/
structure Summary where
  /-- Inputs that satisfied every hypothesis and the conclusion. -/
  held : Nat := 0
  /-- Inputs that did not satisfy the hypotheses. -/
  discarded : Nat := 0
  /-- Attempts for which a generator failed, before any hypotheses could be checked. -/
  generationFailures : Nat := 0
  /-- The first input that satisfied every hypothesis but not the conclusion, one string per binder. -/
  counterexample : Option (List String) := none
  /-- Whether every value of the input types was tried. -/
  exhaustive : Bool := false
  /-- Whether the run was stopped at its deadline. Such a summary carries no counts, because how far
  a run gets depends on the machine. -/
  timedOut : Bool := false
  deriving Repr, BEq, Inhabited

/-- Prints a value for a counterexample. -/
def showValue {α : Type} [Repr α] (a : α) : String :=
  toString (repr a)

/-- Prints a binder and its value for a counterexample. -/
def showBinder {α : Type} [Repr α] (name : String) (a : α) : String :=
  s!"{name} := {repr a}"

/-- Adds one input's verdict to a summary; the first failure is kept as the counterexample. -/
def Summary.add (s : Summary) (v : Verdict) (shown : Thunk (List String)) : Summary :=
  match v with
  | .discarded => { s with discarded := s.discarded + 1 }
  | .held => { s with held := s.held + 1 }
  | .broke => if s.counterexample.isSome then s else { s with counterexample := some shown.get }

/-- The summary of a run stopped at its deadline. -/
def Summary.stopped : Summary := { timedOut := true }

/-- Computes `run ()` on a thread of its own and waits for it until the monotonic clock passes
`deadline` (milliseconds). A run that is still going then is abandoned, even in the middle of one
input: its thread goes on until its input ends, or until the process exits. `run` takes `Unit` so
that nothing in it is computed on the calling thread. -/
def isolated (deadline : Nat) (run : Unit → IO Summary) : IO Summary := do
  if (← IO.monoMsNow) ≥ deadline then return .stopped
  -- A poll can wake after the deadline even when the worker finished in time.
  let task ← IO.mapTask (fun _ => do
    let result ← run ()
    if (← IO.monoMsNow) ≥ deadline then return Summary.stopped
    return result) (.pure ()) (prio := .dedicated)
  let mut pause : UInt32 := 1
  while !(← IO.hasFinished task) do
    if (← IO.monoMsNow) ≥ deadline then return .stopped
    IO.sleep pause
    pause := min 10 (pause + 1)
  IO.ofExcept task.get

/-- Runs every input of a finite enumeration, stopping at the first counterexample or when the
monotonic clock passes `deadline` (milliseconds). -/
def runAll (inputs : List (Unit → Verdict × Thunk (List String))) (deadline : Nat) : IO Summary := do
  let mut s : Summary := { exhaustive := true }
  for input in inputs do
    if (← IO.monoMsNow) ≥ deadline then return .stopped
    let (v, shown) := input ()
    s := s.add v shown
    if s.counterexample.isSome then return s
  return s

/-- Runs `count` random inputs from `gen` with a fixed `seed`, growing the size from 0 towards
`maxSize` (input `i` has size `i * maxSize / count`, so every size is below a positive `maxSize`),
and stops at the first counterexample or when the monotonic clock passes `deadline`
(milliseconds). -/
def runRandom (gen : Gen (Verdict × Thunk (List String))) (count maxSize seed deadline : Nat) :
    IO Summary := do
  let mut stdGen := mkStdGen seed
  let mut s : Summary := {}
  for i in [0:count] do
    if (← IO.monoMsNow) ≥ deadline then return .stopped
    let size := i * maxSize / (max count 1)
    match ReaderT.run (StateT.run gen (ULift.up stdGen)) ⟨size⟩ with
    | Except.ok ((v, shown), g) =>
      stdGen := g.down
      s := s.add v shown
      if s.counterexample.isSome then return s
    | Except.error _ =>
      -- The generator returns no updated state on failure. Do not retry the same draw.
      stdGen := (RandomGen.next stdGen).2
      s := { s with generationFailures := s.generationFailures + 1 }
  return s

/-- Draws a value by sampling the proxy of a `SampleableExt` instance and interpreting it. -/
def sample (α : Type) [SampleableExt α] : Gen α :=
  SampleableExt.interp <$> (Arbitrary.arbitrary : Gen (SampleableExt.proxy α))

end Leanassay
