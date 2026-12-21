import Leanassay

open Plausible

-- An error discards the generator's updated state; the outer loop must still advance its stream.
#eval (do
  let seed := 0
  let first := (RandomGen.next (mkStdGen seed)).1
  let gen : Gen (Leanassay.Verdict × Thunk (List String)) := do
    if (← Rand.next) == first then throw Gen.genericFailure
    pure (.held, ⟨fun _ => []⟩)
  let s ← Leanassay.runRandom gen 4 0 seed ((← IO.monoMsNow) + 30000)
  unless s.held == 3 && s.generationFailures == 1 && s.discarded == 0 do
    throw (IO.userError s!"expected one failed draw and three held inputs, got {repr s}") : IO Unit)

#guard Leanassay.countFor 1000 30000 20 { held := 10, discarded := 10 } == 1000
#guard Leanassay.countFor 1000 30000 20 { held := 10, discarded := 10, generationFailures := 980 } == 8000
#guard Leanassay.countFor 1000 30000 20 { discarded := 1000, timedOut := true } == 1000
